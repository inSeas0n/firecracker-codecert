/*
 * FirecrackerCodeCert v1.0.0 — Linux Kernel <linux/seccomp.h> & <linux/filter.h>
 * Classic-BPF Filter Parity & M4 Witness Oracle (C11, -Wall -Wextra -Werror, ASan+UBSan).
 *
 * Compiles real `struct sock_filter` classic-BPF programs matching Firecracker's
 * `seccompiler` allowlist layout:
 *   1. Load `offsetof(struct seccomp_data, arch)`
 *   2. Compare against `expected_arch`; on mismatch return `SECCOMP_RET_KILL_PROCESS`
 *   3. Load `offsetof(struct seccomp_data, nr)`
 *   4. Match each allowlisted syscall -> `SECCOMP_RET_ALLOW`
 *   5. Unconditional fallback -> `SECCOMP_RET_KILL_PROCESS`
 *
 * Modes:
 *   <golden_vectors.json> : Parse every `engine == "c11"` vector directly from JSON
 *                           (0 hardcoded test tables), execute compiled `struct sock_filter`
 *                           over `struct seccomp_data`, verify live kernel `PR_SET_SECCOMP`
 *                           acceptance in a forked child, and emit JSON parity summary.
 *   --witness-m4          : Execute M4 runtime fail-closed witness (wrong arch + unlisted
 *                           ptrace syscall); exits non-zero with `WITNESS_M4_SECCOMP_DEFAULT_ALLOW`
 *                           if the filter weakens kill fallback or arch validation.
 */

#define _GNU_SOURCE

#include <errno.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

#define MAX_ALLOWLIST 64
#define MAX_BPF_PROG 256
#define MAX_JSON_BYTES (2u * 1024u * 1024u)

/* Firecracker core VMM allowlist matching Lean `firecrackerCoreAllowlist`. */
static const uint32_t DEFAULT_ALLOWLIST[] = {
    0u, 1u, 3u, 5u, 8u, 9u, 11u, 12u, 16u, 19u, 20u, 60u, 202u, 231u
};

static size_t compile_firecracker_seccomp_bpf(
    uint32_t expected_arch,
    const uint32_t *allowlist,
    size_t allow_len,
    struct sock_filter *out,
    size_t cap
) {
    if (allow_len > MAX_ALLOWLIST) {
        return 0;
    }
    size_t needed = 4u + 2u * allow_len + 1u;
    if (needed > cap || needed > BPF_MAXINSNS) {
        return 0;
    }
    size_t k = 0;

    /* Validate AUDIT_ARCH first; fail closed with SECCOMP_RET_KILL_PROCESS on mismatch. */
    out[k++] = (struct sock_filter)BPF_STMT(
        BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, arch)
    );
    out[k++] = (struct sock_filter)BPF_JUMP(
        BPF_JMP | BPF_JEQ | BPF_K, expected_arch, 1, 0
    );
    out[k++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS);

    /* Load syscall number and dispatch allowlist rules. */
    out[k++] = (struct sock_filter)BPF_STMT(
        BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, nr)
    );
    for (size_t i = 0; i < allow_len; ++i) {
        out[k++] = (struct sock_filter)BPF_JUMP(
            BPF_JMP | BPF_JEQ | BPF_K, allowlist[i], 0, 1
        );
        out[k++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW);
    }

    /* Fail-closed default action for every unlisted syscall. */
    out[k++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS);
    return k;
}

/* Deterministic Linux classic-BPF interpreter over `struct sock_filter` and `struct seccomp_data`. */
static uint32_t eval_classic_bpf(
    const struct sock_filter *prog,
    size_t prog_len,
    const struct seccomp_data *sd
) {
    uint32_t acc = 0;
    size_t pc = 0;
    const uint8_t *raw = (const uint8_t *)sd;

    for (size_t step = 0; step < prog_len + 1u && pc < prog_len; ++step) {
        struct sock_filter ins = prog[pc];
        switch (ins.code) {
            case (BPF_LD | BPF_W | BPF_ABS): {
                if ((size_t)ins.k + 4u > sizeof(struct seccomp_data)) {
                    return SECCOMP_RET_KILL_PROCESS;
                }
                uint32_t val = 0;
                memcpy(&val, raw + ins.k, sizeof(val));
                acc = val;
                pc += 1u;
                break;
            }
            case (BPF_JMP | BPF_JEQ | BPF_K): {
                pc += 1u + (acc == ins.k ? (size_t)ins.jt : (size_t)ins.jf);
                break;
            }
            case (BPF_RET | BPF_K): {
                return ins.k;
            }
            default: {
                return SECCOMP_RET_KILL_PROCESS;
            }
        }
    }
    return SECCOMP_RET_KILL_PROCESS;
}

/* Live Linux kernel SECCOMP_SET_MODE_FILTER check inside a forked child so parent stays unrestricted. */
static int verify_live_kernel_seccomp_install(
    const struct sock_filter *prog,
    size_t prog_len
) {
    fflush(stdout);
    fflush(stderr);
    pid_t pid = fork();
    if (pid < 0) {
        return 0;
    }
    if (pid == 0) {
        if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) {
            _exit(21);
        }
        struct sock_fprog fprog;
        fprog.len = (unsigned short)prog_len;
        fprog.filter = (struct sock_filter *)prog;
        if (prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &fprog) != 0) {
            _exit(22);
        }
        /* Invoke allowlisted `exit_group(0)` immediately under active kernel filter. */
        syscall(SYS_exit_group, 0);
        _exit(23);
    }
    int status = 0;
    if (waitpid(pid, &status, 0) < 0) {
        return 0;
    }
    return WIFEXITED(status) && WEXITSTATUS(status) == 0;
}

static int parse_u32_field(const char *obj, const char *end, const char *key, uint32_t *out) {
    const char *p = strstr(obj, key);
    if (!p || p >= end) {
        return 0;
    }
    p += strlen(key);
    while (p < end && (*p == ' ' || *p == '\t' || *p == ':')) {
        ++p;
    }
    char *ep = NULL;
    unsigned long long v = strtoull(p, &ep, 10);
    if (ep == p || v > 0xFFFFFFFFULL) {
        return 0;
    }
    *out = (uint32_t)v;
    return 1;
}

static int parse_bool_field(const char *obj, const char *end, const char *key, int *out) {
    const char *p = strstr(obj, key);
    if (!p || p >= end) {
        return 0;
    }
    p += strlen(key);
    while (p < end && (*p == ' ' || *p == '\t' || *p == ':')) {
        ++p;
    }
    if ((size_t)(end - p) >= 4u && strncmp(p, "true", 4u) == 0) {
        *out = 1;
        return 1;
    }
    if ((size_t)(end - p) >= 5u && strncmp(p, "false", 5u) == 0) {
        *out = 0;
        return 1;
    }
    return 0;
}

static int parse_id_field(const char *obj, const char *end, char *buf, size_t cap) {
    const char *p = strstr(obj, "\"id\"");
    if (!p || p >= end) {
        return 0;
    }
    p = strchr(p + 4, ':');
    if (!p || p >= end) {
        return 0;
    }
    p = strchr(p + 1, '"');
    if (!p || p >= end) {
        return 0;
    }
    ++p;
    const char *q = strchr(p, '"');
    if (!q || q >= end) {
        return 0;
    }
    size_t n = (size_t)(q - p);
    if (n + 1u > cap) {
        n = cap - 1u;
    }
    memcpy(buf, p, n);
    buf[n] = '\0';
    return 1;
}

static int run_m4_witness(void) {
    struct sock_filter prog[MAX_BPF_PROG];
    size_t allow_len = sizeof(DEFAULT_ALLOWLIST) / sizeof(DEFAULT_ALLOWLIST[0]);
    size_t prog_len = compile_firecracker_seccomp_bpf(
        AUDIT_ARCH_X86_64, DEFAULT_ALLOWLIST, allow_len, prog, MAX_BPF_PROG
    );
    if (prog_len == 0) {
        fprintf(stderr, "WITNESS_M4_SECCOMP_DEFAULT_ALLOW: bpf compilation failed\n");
        return 1;
    }

    struct seccomp_data wrong_arch_sd;
    memset(&wrong_arch_sd, 0, sizeof(wrong_arch_sd));
    wrong_arch_sd.arch = AUDIT_ARCH_I386;
    wrong_arch_sd.nr = 0; /* read */
    uint32_t act_arch = eval_classic_bpf(prog, prog_len, &wrong_arch_sd);
    if (act_arch != SECCOMP_RET_KILL_PROCESS) {
        fprintf(
            stderr,
            "WITNESS_M4_SECCOMP_DEFAULT_ALLOW: wrong AUDIT_ARCH_I386 returned 0x%08x instead of KILL_PROCESS\n",
            act_arch
        );
        return 1;
    }

    struct seccomp_data unlisted_sd;
    memset(&unlisted_sd, 0, sizeof(unlisted_sd));
    unlisted_sd.arch = AUDIT_ARCH_X86_64;
    unlisted_sd.nr = 101; /* ptrace */
    uint32_t act_nr = eval_classic_bpf(prog, prog_len, &unlisted_sd);
    if (act_nr != SECCOMP_RET_KILL_PROCESS) {
        fprintf(
            stderr,
            "WITNESS_M4_SECCOMP_DEFAULT_ALLOW: unlisted syscall ptrace(101) returned 0x%08x instead of KILL_PROCESS\n",
            act_nr
        );
        return 1;
    }

    struct seccomp_data ok_sd;
    memset(&ok_sd, 0, sizeof(ok_sd));
    ok_sd.arch = AUDIT_ARCH_X86_64;
    ok_sd.nr = 1; /* write */
    uint32_t act_ok = eval_classic_bpf(prog, prog_len, &ok_sd);
    if (act_ok != SECCOMP_RET_ALLOW) {
        fprintf(stderr, "unexpected allowlist rejection: 0x%08x\n", act_ok);
        return 1;
    }

    printf("M4_SECCOMP_WITNESS_CLEAN_OK\n");
    return 0;
}

static int run_golden_parity(const char *json_path) {
    FILE *fp = fopen(json_path, "rb");
    if (!fp) {
        fprintf(stderr, "cannot open golden vectors file: %s\n", json_path);
        return 2;
    }
    if (fseek(fp, 0, SEEK_END) != 0) {
        fclose(fp);
        return 2;
    }
    long sz = ftell(fp);
    if (sz <= 0 || (unsigned long)sz > MAX_JSON_BYTES) {
        fclose(fp);
        return 2;
    }
    rewind(fp);
    char *buf = (char *)malloc((size_t)sz + 1u);
    if (!buf) {
        fclose(fp);
        return 2;
    }
    size_t got = fread(buf, 1u, (size_t)sz, fp);
    fclose(fp);
    buf[got] = '\0';

    /* Parse top-level seccomp_allowlist from JSON (zero hardcoded vector tables). */
    uint32_t allowlist[MAX_ALLOWLIST];
    size_t allow_len = 0;
    const char *al_key = strstr(buf, "\"seccomp_allowlist\"");
    if (!al_key) {
        free(buf);
        fprintf(stderr, "missing seccomp_allowlist in JSON\n");
        return 2;
    }
    const char *al_start = strchr(al_key, '[');
    const char *al_end = al_start ? strchr(al_start, ']') : NULL;
    if (!al_start || !al_end) {
        free(buf);
        return 2;
    }
    const char *ap = al_start + 1;
    while (ap < al_end && allow_len < MAX_ALLOWLIST) {
        while (ap < al_end && (*ap == ' ' || *ap == ',' || *ap == '\n' || *ap == '\r' || *ap == '\t')) {
            ++ap;
        }
        if (ap >= al_end) {
            break;
        }
        char *ep = NULL;
        unsigned long long nr = strtoull(ap, &ep, 10);
        if (ep == ap) {
            break;
        }
        allowlist[allow_len++] = (uint32_t)nr;
        ap = ep;
    }

    const char *vec_key = strstr(buf, "\"vectors\"");
    if (!vec_key) {
        free(buf);
        return 2;
    }

    int checked = 0;
    int matched = 0;
    int mismatches = 0;
    int kernel_smoke_ok = 0;
    const char *cursor = vec_key;

    while ((cursor = strstr(cursor, "\"engine\": \"c11\"")) != NULL) {
        const char *row_start = cursor;
        while (row_start > vec_key && *row_start != '{') {
            --row_start;
        }
        const char *row_end = strstr(cursor, "\"kind\": \"seccomp_bpf\"");
        if (!row_end) {
            cursor += 15;
            continue;
        }
        const char *brace = strchr(row_end, '}');
        if (!brace) {
            break;
        }
        const char *outer_end = strchr(brace + 1, '}');
        if (!outer_end) {
            break;
        }

        char id_buf[32];
        int exp_acc = 0;
        int lean_acc = 0;
        uint32_t out1 = 0;
        uint32_t arch = 0;
        uint32_t expected_arch = 0;
        uint32_t syscall_nr = 0;

        if (!parse_id_field(row_start, outer_end, id_buf, sizeof(id_buf)) ||
            !parse_bool_field(row_start, outer_end, "\"expected_accept\"", &exp_acc) ||
            !parse_bool_field(row_start, outer_end, "\"lean_accept\"", &lean_acc) ||
            !parse_u32_field(row_start, outer_end, "\"out1\"", &out1) ||
            !parse_u32_field(row_end, outer_end, "\"arch\"", &arch) ||
            !parse_u32_field(row_end, outer_end, "\"expected_arch\"", &expected_arch) ||
            !parse_u32_field(row_end, outer_end, "\"syscall_nr\"", &syscall_nr)) {
            fprintf(stderr, "parse error in c11 vector row\n");
            free(buf);
            return 2;
        }

        struct sock_filter prog[MAX_BPF_PROG];
        size_t prog_len = compile_firecracker_seccomp_bpf(
            expected_arch, allowlist, allow_len, prog, MAX_BPF_PROG
        );
        if (prog_len == 0) {
            fprintf(stderr, "BPF compile failed for %s\n", id_buf);
            free(buf);
            return 2;
        }
        if (checked == 0) {
            kernel_smoke_ok = verify_live_kernel_seccomp_install(prog, prog_len);
        }

        struct seccomp_data sd;
        memset(&sd, 0, sizeof(sd));
        sd.arch = arch;
        sd.nr = (int)syscall_nr;

        uint32_t actual_action = eval_classic_bpf(prog, prog_len, &sd);
        int actual_allow = (actual_action == SECCOMP_RET_ALLOW) ? 1 : 0;

        checked += 1;
        if (actual_allow == lean_acc && lean_acc == exp_acc && actual_action == out1) {
            matched += 1;
        } else {
            mismatches += 1;
            fprintf(
                stderr,
                "FAIL_PARITY_MISMATCH %s c11=%s lean=%s expected=%s action=0x%08x expected_out1=0x%08x\n",
                id_buf,
                actual_allow ? "true" : "false",
                lean_acc ? "true" : "false",
                exp_acc ? "true" : "false",
                actual_action,
                out1
            );
        }
        cursor = outer_end + 1;
    }

    free(buf);
    int passed = (checked == 16 && matched == checked && mismatches == 0 && kernel_smoke_ok == 1);
    printf(
        "{\"schema_version\":\"firecracker-c11-seccomp-parity-v1\","
        "\"checked_vectors\":%d,\"matched_vectors\":%d,\"mismatches\":%d,"
        "\"kernel_seccomp_install_smoke\":%s,\"passed\":%s}\n",
        checked,
        matched,
        mismatches,
        kernel_smoke_ok ? "true" : "false",
        passed ? "true" : "false"
    );
    return passed ? 0 : 1;
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--witness-m4") == 0) {
        return run_m4_witness();
    }
    if (argc == 2) {
        return run_golden_parity(argv[1]);
    }
    fprintf(stderr, "Usage: %s <golden_vectors.json> | --witness-m4\n", argv[0]);
    return 2;
}
