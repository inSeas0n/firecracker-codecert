#!/usr/bin/env python3
"""Isolated TempDir BugInjection reintroduction runner (Rust + WSL2 Base64-Tar C11 ASan+UBSan).

Eliminates Windows `[WinError 32]` TempDir handle locks by transporting C11 seccomp-BPF
sources into WSL2 Ubuntu `/tmp` strictly via in-memory Base64-encoded tar piped over
`wsl -d Ubuntu -- bash -s` (zero Windows-mounted 9P temporary directory locks).
"""

from __future__ import annotations

import argparse
import base64
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
from pathlib import Path
from typing import Any

HARNESS_PKG = "firecracker_codecert_harness"
UPSTREAM_VM_MEM_PKG = "vm-memory"
DEFAULT_TARGET_SUBDIR = "firecracker_codecert_reintro_target"
DEFAULT_COPY_IGNORE = frozenset(
    {
        ".git",
        ".lake",
        ".pytest_cache",
        ".ruff_cache",
        ".venv",
        "__pycache__",
        "target",
        "docs",
        "build",
        "tests",
    }
)

COMPILE_ERROR_MARKERS = (
    "COMPILE_ERROR_NOT_WITNESS",
    "could not compile",
    "error[E",
    "aborting due to",
    "failed to compile",
    "error: ",
    "undefined reference to",
)


def lf_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def sanitize_output_text(text: str) -> str:
    """Scrub Windows/WSL temp paths, ASLR offsets, BuildIds, and PIDs from logs."""
    out = re.sub(
        r"[A-Za-z]:\\+" + "Users" + r"\\+[^\\\"\s]+\\+" + "AppData" + r"\\+" + "Local" + r"\\+" + "Temp" + r"\\+[^\\\"\s]+(?:\\+[^\\\"\s]+)*",
        "<TempDir>",
        text,
    )
    out = re.sub(
        r"/mnt/[a-z]/" + "Users" + r"/[^/\s]+/" + "AppData" + r"/" + "Local" + r"/" + "Temp" + r"/[^\s'\"]+",
        "<TempDir>",
        out,
    )
    out = re.sub(r"/home/[^/\s]+/" + r"\.cache/[^\s'\"]+", "<WSLCache>", out)
    out = re.sub(r"/tmp/fc_[A-Za-z0-9_.-]+(?:/[^\s'\"]*)?", "<WSLTempDir>", out)
    out = re.sub(r"\+0x[0-9a-fA-F]+", "+<offset>", out)
    out = re.sub(r"\(BuildId: [^)]+\)", "(BuildId: <redacted>)", out)
    out = re.sub(r"==\d+==", "==<pid>==", out)
    return out


def classify_reintro_result(
    rc: int, combined: str, expected_token: str, *, mode: str = "rust"
) -> tuple[str, bool, str]:
    """Fail-closed classifier distinguishing runtime witness catches from rc=0 mirages & compile errors."""
    if rc == 0:
        return (
            "FAIL_SILENT_PASS_MIRAGE",
            False,
            "verifier exited rc=0 on injected bug (silent pass mirage)",
        )

    if mode == "c11":
        if rc == 99 or "COMPILE_ERROR_NOT_WITNESS" in combined:
            return (
                "FAIL_COMPILE_ERROR_NOT_WITNESS",
                False,
                "C11 gcc -Wall -Wextra -Werror build failed before runtime witness execution",
            )
        if expected_token not in combined:
            return (
                "FAIL_MISSING_WITNESS_TOKEN",
                False,
                f"C11 verifier exited rc={rc} without expected token {expected_token!r}",
            )
        return (
            "PASS_BUG_CAUGHT",
            True,
            f"C11 ASan+UBSan runtime witness caught injected bug (rc={rc}) with token {expected_token}",
        )

    has_runtime_fail = "test result: FAILED" in combined
    has_compile_err = any(marker in combined for marker in COMPILE_ERROR_MARKERS)
    if has_compile_err and not has_runtime_fail:
        return (
            "FAIL_COMPILE_ERROR_NOT_WITNESS",
            False,
            "cargo build failed before executing runtime witness test",
        )

    if not has_runtime_fail or expected_token not in combined:
        return (
            "FAIL_MISSING_WITNESS_TOKEN",
            False,
            f"verifier exited rc={rc} without runtime failure + expected token {expected_token!r}",
        )

    return (
        "PASS_BUG_CAUGHT",
        True,
        f"runtime witness caught injected bug (rc={rc}) with token {expected_token}",
    )


def _shared_cargo_target_dir() -> Path:
    override = os.environ.get("FIRECRACKER_CODECERT_SHARED_TARGET_DIR", "").strip()
    target = Path(override) if override else Path(tempfile.gettempdir()) / DEFAULT_TARGET_SUBDIR
    target.mkdir(parents=True, exist_ok=True)
    return target


def _cargo_env(case_id: str, repo_dir: Path) -> dict[str, str]:
    env = os.environ.copy()
    env["CARGO_TARGET_DIR"] = str(_shared_cargo_target_dir())
    env["CARGO_BUILD_JOBS"] = "4"
    env["CARGO_NET_OFFLINE"] = "true"
    env["RUSTC_WRAPPER"] = ""
    env["CARGO_BUILD_RUSTC_WRAPPER"] = ""
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["ELAN_NO_UPDATE"] = "1"
    env["PYTHONUTF8"] = "1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["FIRECRACKER_CODECERT_REBUILD_NONCE"] = f"{case_id}:{repo_dir.resolve()}:{time.time_ns()}"
    return env


def _run_cargo_witness(
    repo_dir: Path,
    case_id: str,
    test_name: str | None,
    timeout_sec: int = 180,
) -> tuple[int, str]:
    manifest = repo_dir / "rust_harness" / "Cargo.toml"
    env = _cargo_env(case_id, repo_dir)

    clean_cmd = [
        "cargo",
        "clean",
        "--offline",
        "--locked",
        "--manifest-path",
        str(manifest),
        "-p",
        UPSTREAM_VM_MEM_PKG,
        "-p",
        HARNESS_PKG,
    ]
    clean_proc = subprocess.run(
        clean_cmd,
        cwd=str(repo_dir),
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout_sec,
        check=False,
    )
    if clean_proc.returncode != 0:
        combined_clean = f"{clean_proc.stdout}\n{clean_proc.stderr}"
        return clean_proc.returncode, f"COMPILE_ERROR_NOT_WITNESS\ncargo clean failed:\n{combined_clean}"

    test_cmd = [
        "cargo",
        "test",
        "--offline",
        "--locked",
        "--manifest-path",
        str(manifest),
        "--test",
        "bug_injection_witnesses",
    ]
    if test_name:
        test_cmd.append(test_name)
    test_cmd.extend(["--", "--test-threads=1", "--nocapture"])
    if test_name:
        test_cmd.append("--exact")

    proc = subprocess.run(
        test_cmd,
        cwd=str(repo_dir),
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout_sec,
        check=False,
    )
    return proc.returncode, f"{proc.stdout}\n{proc.stderr}"


def run_c11_seccomp_in_wsl_tar(
    c_src_path: Path,
    *,
    golden_json_path: Path | None = None,
    mode: str = "witness_m4",
    timeout_sec: int = 90,
) -> tuple[int, str]:
    """Zero-lock Base64-Tar-over-`wsl -d Ubuntu -- bash -s` C11 ASan+UBSan runner (0 WinError 32).

    On native Linux CI (`sys.platform != 'win32'`), compiles directly in a Linux `TemporaryDirectory`.
    """
    c_bytes = c_src_path.read_bytes().replace(b"\r\n", b"\n")
    json_bytes = (
        golden_json_path.read_bytes().replace(b"\r\n", b"\n")
        if golden_json_path is not None
        else None
    )

    if sys.platform != "win32":
        with tempfile.TemporaryDirectory(prefix="fc_c11_linux_") as td:
            tdp = Path(td)
            src = tdp / "seccomp_bpf_parity.c"
            src.write_bytes(c_bytes)
            bin_path = tdp / "seccomp_bpf_parity"
            comp = subprocess.run(
                [
                    "gcc",
                    "-std=c11",
                    "-O2",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-fsanitize=address,undefined",
                    "-o",
                    str(bin_path),
                    str(src),
                ],
                capture_output=True,
                text=True,
                timeout=timeout_sec,
                check=False,
            )
            if comp.returncode != 0:
                return 99, f"COMPILE_ERROR_NOT_WITNESS\n{comp.stdout}\n{comp.stderr}"
            env = os.environ.copy()
            env["ASAN_OPTIONS"] = "detect_leaks=0:abort_on_error=1:halt_on_error=1"
            env["UBSAN_OPTIONS"] = "print_stacktrace=1:halt_on_error=1"
            if mode == "witness_m4":
                run_args = [str(bin_path), "--witness-m4"]
            else:
                jp = tdp / "golden_vectors.json"
                assert json_bytes is not None
                jp.write_bytes(json_bytes)
                run_args = [str(bin_path), str(jp)]
            rp = subprocess.run(
                run_args,
                env=env,
                capture_output=True,
                text=True,
                timeout=timeout_sec,
                check=False,
            )
            return rp.returncode, f"{rp.stdout}\n{rp.stderr}"

    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w:gz") as tf:
        ti = tarfile.TarInfo(name="seccomp_bpf_parity.c")
        ti.size = len(c_bytes)
        tf.addfile(ti, io.BytesIO(c_bytes))
        if json_bytes is not None:
            tj = tarfile.TarInfo(name="golden_vectors.json")
            tj.size = len(json_bytes)
            tf.addfile(tj, io.BytesIO(json_bytes))
    b64_payload = base64.b64encode(buf.getvalue()).decode("ascii")

    run_line = (
        '"$W/seccomp_bpf_parity" --witness-m4'
        if mode == "witness_m4"
        else '"$W/seccomp_bpf_parity" "$W/golden_vectors.json"'
    )
    bash_script = (
        "set -u\n"
        'W=$(mktemp -d /tmp/fc_c11_XXXXXX)\n'
        'trap \'rm -rf "$W"\' EXIT\n'
        "base64 -d <<'EOF_TAR_B64' | tar -xzf - -C \"$W\"\n"
        f"{b64_payload}\n"
        "EOF_TAR_B64\n"
        'if ! gcc -std=c11 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined '
        '-o "$W/seccomp_bpf_parity" "$W/seccomp_bpf_parity.c"; then\n'
        '  echo "COMPILE_ERROR_NOT_WITNESS"\n'
        "  exit 99\n"
        "fi\n"
        'ASAN_OPTIONS="detect_leaks=0:abort_on_error=1:halt_on_error=1" '
        'UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1" '
        f"{run_line}\n"
    )

    proc = subprocess.run(
        ["wsl", "-d", "Ubuntu", "--", "bash", "-s"],
        input=bash_script.encode("utf-8"),
        capture_output=True,
        timeout=timeout_sec,
        check=False,
    )
    out_s = proc.stdout.decode("utf-8", errors="replace")
    err_s = proc.stderr.decode("utf-8", errors="replace")
    return proc.returncode, f"{out_s}\n{err_s}"


def _snapshot_mtimes(root: Path) -> dict[str, tuple[int, int]]:
    snap: dict[str, tuple[int, int]] = {}
    skip = frozenset({".git", ".lake", ".pytest_cache", ".ruff_cache", ".venv", "__pycache__", "target"})
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = [d for d in dirnames if d not in skip]
        for fname in filenames:
            fp = Path(dirpath) / fname
            rel = fp.relative_to(root).as_posix()
            st = fp.stat()
            snap[rel] = (st.st_size, st.st_mtime_ns)
    return snap


def _verify_single_case(
    repo_dir: Path,
    case_id: str,
    expected_token: str,
    test_name: str,
    *,
    dual_c11_m4: bool = False,
    timeout_sec: int = 180,
) -> int:
    rc_rust, out_rust = _run_cargo_witness(repo_dir, case_id, test_name, timeout_sec=timeout_sec)

    if dual_c11_m4:
        v_r, p_r, d_r = classify_reintro_result(
            rc_rust, out_rust, "WITNESS_M4_TOKEN_BUCKET_OVERFLOW", mode="rust"
        )
        c_src = repo_dir / "c_seccomp_harness" / "seccomp_bpf_parity.c"
        rc_c11, out_c11 = run_c11_seccomp_in_wsl_tar(
            c_src, mode="witness_m4", timeout_sec=min(90, timeout_sec)
        )
        v_c, p_c, d_c = classify_reintro_result(
            rc_c11, out_c11, "WITNESS_M4_SECCOMP_DEFAULT_ALLOW", mode="c11"
        )

        if v_r == "FAIL_COMPILE_ERROR_NOT_WITNESS" or v_c == "FAIL_COMPILE_ERROR_NOT_WITNESS":
            sanitized = sanitize_output_text(f"{out_rust}\n{out_c11}").replace(
                expected_token, "<REDACTED_ON_COMPILE_ERROR>"
            )
            sys.stdout.write(sanitized)
            sys.stderr.write(f"\nCOMPILE_ERROR_NOT_WITNESS ({case_id}): rust={d_r}; c11={d_c}\n")
            return 2

        sys.stdout.write(sanitize_output_text(f"{out_rust}\n{out_c11}\n"))
        if p_r and p_c:
            sys.stdout.write(f"{expected_token}: both C11 seccomp-BPF and Rust TokenBucket hunks caught\n")
            return 1
        if v_r == "FAIL_SILENT_PASS_MIRAGE" or v_c == "FAIL_SILENT_PASS_MIRAGE":
            return 0
        sys.stderr.write(f"\nFAIL_MISSING_WITNESS_TOKEN ({case_id}): rust={v_r}; c11={v_c}\n")
        return 3

    verdict, passed, detail = classify_reintro_result(rc_rust, out_rust, expected_token, mode="rust")
    if verdict == "FAIL_COMPILE_ERROR_NOT_WITNESS":
        sanitized = sanitize_output_text(out_rust).replace(
            expected_token, "<REDACTED_ON_COMPILE_ERROR>"
        )
        sys.stdout.write(sanitized)
        sys.stderr.write(f"\nCOMPILE_ERROR_NOT_WITNESS ({case_id}): {detail}\n")
        return 2
    sys.stdout.write(sanitize_output_text(out_rust))
    if passed:
        return 1
    if verdict == "FAIL_SILENT_PASS_MIRAGE":
        return 0
    sys.stderr.write(f"\n{verdict} ({case_id}): {detail}\n")
    return 3


def run_standalone(repo_root: Path, spec_path: Path, timeout_sec: int) -> dict[str, Any]:
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    cases = spec["cases"]
    extra_ignore = frozenset({".git", ".lake", ".pytest_cache", ".ruff_cache", ".venv", "__pycache__", "target"}) | frozenset(
        spec.get("copy_ignore") or []
    )

    def _ignore(_src: str, names: list[str]) -> set[str]:
        return {n for n in names if n in extra_ignore}

    before_fp = _snapshot_mtimes(repo_root)
    results: list[dict[str, Any]] = []

    with tempfile.TemporaryDirectory(prefix="firecracker_codecert_reintro_") as td:
        td_root = Path(td)

        # 1. Clean baseline in isolated TempDir (Rust 4/4 + C11 M4 clean witness)
        baseline_repo = td_root / "baseline" / repo_root.name
        shutil.copytree(repo_root, baseline_repo, ignore=_ignore)
        base_rc, base_out = _run_cargo_witness(
            baseline_repo, "CLEAN_BASELINE", None, timeout_sec=timeout_sec
        )
        c11_base_rc, c11_base_out = run_c11_seccomp_in_wsl_tar(
            baseline_repo / "c_seccomp_harness" / "seccomp_bpf_parity.c",
            mode="witness_m4",
            timeout_sec=min(90, timeout_sec),
        )
        baseline_passed = (
            base_rc == 0
            and "test result: ok." in base_out
            and c11_base_rc == 0
            and "M4_SECCOMP_WITNESS_CLEAN_OK" in c11_base_out
        )

        # 2. Mutated cases in isolated TempDirs
        for idx, case in enumerate(cases):
            cid = str(case["case_id"])
            patch_rel = str(case["patch"])
            patch_cwd_rel = str(case.get("patch_cwd") or spec.get("patch_cwd") or ".")
            expected_sha = str(case["patch_sha256"]).lower()
            expected_token = str(case.get("expected_witness_token") or case["expected_tokens"][0])
            test_name = str(case["test_name"])
            dual_c11 = bool(case.get("dual_c11_m4", False))

            tmp_repo = td_root / f"case_{idx}_{cid}" / repo_root.name
            shutil.copytree(repo_root, tmp_repo, ignore=_ignore)
            patch_file = tmp_repo / patch_rel
            actual_sha = lf_sha256(patch_file)
            if actual_sha != expected_sha:
                results.append(
                    {
                        "case_id": cid,
                        "category": case.get("category", "Mutants"),
                        "verdict": "FAIL_PATCH_HASH_MISMATCH",
                        "passed": False,
                        "expected_witness_token": expected_token,
                        "detail": f"patch sha256 mismatch: got {actual_sha}, expected {expected_sha}",
                    }
                )
                continue

            apply_cwd = tmp_repo / patch_cwd_rel
            ap = subprocess.run(
                ["git", "apply", str(patch_file.resolve())],
                cwd=str(apply_cwd),
                capture_output=True,
                text=True,
                check=False,
            )
            if ap.returncode != 0:
                results.append(
                    {
                        "case_id": cid,
                        "category": case.get("category", "Mutants"),
                        "verdict": "FAIL_PATCH_APPLY",
                        "passed": False,
                        "expected_witness_token": expected_token,
                        "detail": f"git apply failed: {ap.stderr.strip()}",
                    }
                )
                continue

            rc_rust, out_rust = _run_cargo_witness(
                tmp_repo, cid, test_name, timeout_sec=timeout_sec
            )
            if dual_c11:
                v_r, p_r, d_r = classify_reintro_result(
                    rc_rust, out_rust, "WITNESS_M4_TOKEN_BUCKET_OVERFLOW", mode="rust"
                )
                rc_c11, out_c11 = run_c11_seccomp_in_wsl_tar(
                    tmp_repo / "c_seccomp_harness" / "seccomp_bpf_parity.c",
                    mode="witness_m4",
                    timeout_sec=min(90, timeout_sec),
                )
                v_c, p_c, d_c = classify_reintro_result(
                    rc_c11, out_c11, "WITNESS_M4_SECCOMP_DEFAULT_ALLOW", mode="c11"
                )
                passed = p_r and p_c
                verdict = "PASS_BUG_CAUGHT" if passed else (v_c if not p_c else v_r)
                detail = f"rust={d_r}; c11={d_c}"
                exit_code = rc_rust if rc_rust != 0 else rc_c11
            else:
                verdict, passed, detail = classify_reintro_result(
                    rc_rust, out_rust, expected_token, mode="rust"
                )
                exit_code = rc_rust

            results.append(
                {
                    "case_id": cid,
                    "category": case.get("category", "Mutants"),
                    "verdict": verdict,
                    "passed": passed,
                    "exit_code": exit_code,
                    "expected_witness_token": expected_token,
                    "detail": detail,
                }
            )

    after_fp = _snapshot_mtimes(repo_root)
    live_repo_unchanged = before_fp == after_fp
    caught = sum(1 for r in results if r["passed"])
    all_passed = baseline_passed and caught == len(cases) and live_repo_unchanged
    return {
        "schema_version": "1.0.0",
        "repo_root": repo_root.name,
        "clean_baseline_passed": baseline_passed,
        "cases_total": len(cases),
        "cases_caught": caught,
        "live_repo_unchanged": live_repo_unchanged,
        "passed": all_passed,
        "cases": results,
    }


def run_self_test() -> dict[str, Any]:
    tok = "WITNESS_M1_VMMEM_WRAPPING_GPA_ADD"
    c_tok = "WITNESS_M4_SECCOMP_DEFAULT_ALLOW"
    checks: list[dict[str, Any]] = []

    v1, p1, _ = classify_reintro_result(0, f"test result: ok. {tok}", tok)
    checks.append({"name": "reject_silent_pass_mirage_rc0", "ok": (v1 == "FAIL_SILENT_PASS_MIRAGE" and not p1)})

    v2, p2, _ = classify_reintro_result(101, f"error[E0425]: {tok}\nerror: could not compile `vm-memory`", tok)
    checks.append({"name": "reject_compile_error_spoofing_witness", "ok": (v2 == "FAIL_COMPILE_ERROR_NOT_WITNESS" and not p2)})

    v3, p3, _ = classify_reintro_result(99, f"COMPILE_ERROR_NOT_WITNESS {c_tok}", c_tok, mode="c11")
    checks.append({"name": "reject_c11_compile_error_rc99", "ok": (v3 == "FAIL_COMPILE_ERROR_NOT_WITNESS" and not p3)})

    v4, p4, _ = classify_reintro_result(1, f"{c_tok}: wrong arch returned ALLOW", c_tok, mode="c11")
    checks.append({"name": "accept_c11_runtime_witness", "ok": (v4 == "PASS_BUG_CAUGHT" and p4)})

    all_ok = all(c["ok"] for c in checks)
    return {"self_test_passed": all_ok, "checks": checks}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="FirecrackerCodeCert isolated BugInjection runner.")
    parser.add_argument("--verify-case", default="", help="Run single isolated TempDir case.")
    parser.add_argument("--expected-token", default="", help="Expected WITNESS_* token.")
    parser.add_argument("--test-name", default="", help="Specific Rust integration test name.")
    parser.add_argument("--dual-c11-m4", action="store_true", help="Run both Rust TokenBucket and WSL2 C11 M4 witnesses.")
    parser.add_argument("--spec", default="artifacts/cve_reintro_spec.json", help="Path to CVE-reintro spec JSON.")
    parser.add_argument("--timeout", type=int, default=360, help="Per-case timeout seconds.")
    parser.add_argument("--self-test", action="store_true", help="Run hard-negative classifier tests.")
    parser.add_argument("--write", default="", help="Optional output path for standalone JSON report.")
    ns = parser.parse_args(argv)

    repo_root = Path(__file__).resolve().parent.parent

    if ns.self_test:
        res = run_self_test()
        print(json.dumps(res, indent=2))
        return 0 if res["self_test_passed"] else 1

    if ns.verify_case:
        if not ns.expected_token or not ns.test_name:
            raise SystemExit("--verify-case requires --expected-token and --test-name")
        return _verify_single_case(
            repo_root,
            ns.verify_case,
            ns.expected_token,
            ns.test_name,
            dual_c11_m4=ns.dual_c11_m4,
            timeout_sec=ns.timeout,
        )

    spec_path = (repo_root / ns.spec).resolve()
    report = run_standalone(repo_root, spec_path, timeout_sec=ns.timeout)
    out_json = json.dumps(report, indent=2) + "\n"
    if ns.write:
        Path(ns.write).write_text(out_json, encoding="utf-8", newline="\n")
    else:
        sys.stdout.write(out_json)
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
