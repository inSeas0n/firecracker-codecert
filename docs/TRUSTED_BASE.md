# Trusted Computing Base & Modeling Boundaries (`FirecrackerCodeCert`)

## 1. Anti-Goodhart Dual-TCB Accounting (`43` Scanned Code Files)

`FirecrackerCodeCert` enforces an **Anti-Goodhart Dual-TCB** boundary via `scripts/trust_audit.py` (`anti_goodhart_vendor_excluded = true`): verbatim vendored `lean/Vendor/ConstellationCoreSingle.lean` (`v3.0.0`, `22,500` stripped code LOC, `1,186,139` bytes, SHA-256 `0913be806d54483676e3aad9579486d5737421653eecd404dbee34c8b7ff178e`) is strictly **excluded** from the project-owned Tier-1 denominator so vendored library volume can never dilute a project-owned Tier-1 specification breach.

### 1.1 Four-Strata Project-Owned TCB (Governing `<= 5.00%` Gate)

| Stratum | Scope | Files | Code LOC | Share of Project-Owned |
| :--- | :--- | :---: | :---: | :---: |
| **Stratum 1 (Tier-1 Spec)** | `lean/FirecrackerCodeCert/Spec/SecuritySpec.lean` | 1 | **102** | **1.5982%** (`<= 5.00%`) |
| **Stratum 2 (Tier-2 Models)** | `lean/FirecrackerCodeCert/Spec/{Types,GuestMemory,VirtioChain,VirtioIndirectWrap,SeccompRateLimiter,VectorSchema}.lean` | 6 | **808** | 12.6606% |
| **Stratum 3 (Disjoint Proofs)** | `lean/FirecrackerCodeCert/Proofs/*.lean`, `lean/BugInjection/**/*.lean`, `lean/{FirecrackerCodeCert,Challenge,VerifyAxioms,EmitGoldenVectors}.lean` | 22 | **1,871** | 29.3168% |
| **Stratum 4 (Safe Host Code)** | `#![forbid(unsafe_code)]` Rust (`rust_harness/`) + Linux C11 ASan+UBSan (`c_seccomp_harness/`) + AST-scanned Python (`scripts/`, `tests/`) | 13 | **3,601** | 56.4243% |
| **4-Strata Project-Owned Total** | **Exact Disjoint Partition (`partition_sum_exact = true`)** | **42** | **6,382** | **100.0000%** |

- **Dynamic BFS Transitive Tier-1 Import Closure:** `FirecrackerCodeCert.Spec.SecuritySpec` (`102` LOC) + `FirecrackerCodeCert.Spec.Types` (`45` LOC) = **`147` LOC (`2.3034% <= 5.00%`)**.
- **Stratum-2 Per-File Breakdown** (exact from `artifacts/trust_boundary_report.json["per_file"]`):
  - `lean/FirecrackerCodeCert/Spec/Types.lean`: `45` LOC
  - `lean/FirecrackerCodeCert/Spec/GuestMemory.lean`: `79` LOC
  - `lean/FirecrackerCodeCert/Spec/VirtioChain.lean`: `107` LOC
  - `lean/FirecrackerCodeCert/Spec/VirtioIndirectWrap.lean`: `71` LOC
  - `lean/FirecrackerCodeCert/Spec/SeccompRateLimiter.lean`: `134` LOC
  - `lean/FirecrackerCodeCert/Spec/VectorSchema.lean`: `372` LOC

### 1.2 Five-Strata Full-Repository Sum (Transparent Reporting)

| Stratum | Files | Code LOC | Share of Full Repo |
| :--- | :---: | :---: | :---: |
| **Strata 1–4 (Project-Owned)** | 42 | 6,382 | 22.0968% |
| **Stratum 5 (Vendored `ConstellationCoreSingle.lean` v3.0.0 — Excluded from Tier-1)** | 1 | 22,500 | 77.9032% |
| **5-Strata Full-Repository Total** | **43** | **28,882** | **100.0000%** |
| **Full-Repository Tier-1 Ratio (`102 / 28,882`)** | — | — | **0.3532%** |

## 2. Static Security Scanners, `rc trust-audit`, & Kernel #6 Reconciliation

- **Zero-Exemption Python AST Scanner:** `scripts/trust_audit.py` scans every `.py` file (including itself) via `ast.parse` + `ast.walk` with 8-round fixed-point alias propagation across `Assign`, `AnnAssign`, `NamedExpr`, unpacking, `importlib.import_module`, `getattr`, `__builtins__` subscripts, and `**kw` `shell=True` dicts (`0` violations; `26/26` `self-test` checks passing including `anti_goodhart_vendor_excluded`).
- **Lean 4 Lexer (`strip_lean_preserving_interpolations`):** Preserves executable `{...}` expressions inside arbitrary `<ident>!"..."` interpolations (`s!"`, `m!"`, `f!"`, `panic!"`) while masking comments, plain/raw strings, char literals, and quoted Name literals (`0` holes across `29` project Lean files).
- **Rust Scanner (`#![forbid(unsafe_code)]`, `re.DOTALL`):** Every `.rs` file under `rust_harness/` carries `#![forbid(unsafe_code)]` with `0` `unsafe` blocks, functions, traits, or `extern` blocks.
- **C11 Scanner (`c_seccomp_harness/seccomp_bpf_parity.c`):** Compiled with `gcc -std=c11 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined` and audited for zero unsafe C calls (`gets`, `strcpy`, `strcat`, `sprintf`, `vsprintf`, `scanf`, `system`, `popen`).
- **Exact Reconciliation with `rc trust-audit boundary`:** Both `scripts/trust_audit.py` and `rc trust-audit boundary . --exclude-dir third_party --exclude-dir neg` report identical full-repository stripped code LOC: **`28,882` LOC across `43` files** (`25,281` machine-verified Lean LOC + `3,601` safe host LOC, `0` boundary items, `sorry_count = 0`, `critical_lean_hole_count = 0`, `beta_audit = 0.0000%`, `PASS_BOUNDARY_WITHIN_BUDGET`).
- **Palomar Kernel #6 (`#trusted_closure`):** `agent_evolve.trusted_closure_audit` (`strict_spec_only=True`) certifies **`PASS_TRUSTED_CLOSURE`** across all `44/44` `Challenge.lean` theorems (`smuggled_outside_tier1_count = 0`, `axiom_stub_theorems = 0`, `sorry_count = 0`, `forbidden_axiom_count = 0`, `beta_kernel_ex_vendor = 0.363636`, `beta_kernel_inclusive = 0.422378`).
- **`ConstellationCore v3.0.0` Reuse Audit:** `rc trust-audit reuse-audit --repo . --require-core-pin --strict` confirms `PIN_VERIFIED`, `matches_latest_core = true`, **8 canon pillars consumed** (`BugCert`, `ByteSec`, `CoopProof`, `MemLayout`, `OSKernel`, `Protocol`, `TrustedClosure`, `WireJson`), **36 canon references**, and **`0` duplicate candidates**.

## 3. Execution Surface Modes (Direct Crate vs. Verbatim Extracted vs. Linux C11)

To run 100% natively on Windows `rustc` (`#![forbid(unsafe_code)]`, `0` unsafe in project code) while exercising Linux kernel seccomp-BPF bytecode under real `<linux/seccomp.h>` and `<linux/filter.h>`, `FirecrackerCodeCert` explicitly separates three verified execution surfaces:

1. **`direct_public_crate_api` (`vm-memory 0.18.0`, Pillar `P1` & Mutant `M1`):** `rust_harness/Cargo.toml` links read-only `third_party/vm-memory` directly as a Cargo path dependency with `default-features = false, features = ["backend-mmap"]` (avoiding the Windows `rawfd` `compile_error!`). Every `P1` golden vector (`V001`–`V032`) and `M1` witness exercises `GuestAddress::checked_add`, `GuestMemoryRegion::check_address`, and `GuestMemoryMmap::from_ranges` verbatim.
2. **`verbatim_build_rs_extracted` (`virtio-queue 0.18.0` & Firecracker `rate_limiter`, Pillars `P2`–`P4` & Mutants `M2`–`M4`):** Upstream `vm-virtio` hard-enables `vm-memory`'s Linux `rawfd` feature and `unsafe impl ByteValued` in `desc/split.rs`, while `firecracker/src/vmm` depends on Linux `kvm-ioctls`/`timerfd`. `rust_harness/build.rs` therefore extracts verbatim unmodified function/struct slices directly from `third_party/vm-virtio/virtio-queue/src/{chain.rs, queue.rs}` and `third_party/firecracker/src/vmm/src/rate_limiter/mod.rs` using unique source anchors and `cargo:rerun-if-changed` hooks, compiling them inside `#![forbid(unsafe_code)]`. Applying `patches/m02..m04_*.diff` to `third_party/` directly mutates the extracted upstream code in isolated TempDirs without any inline re-implementation.
3. **`linux_c11_seccomp_bpf` (`c_seccomp_harness/seccomp_bpf_parity.c`, Pillar `P4` & Mutant `M4`):** Compiled with GCC `13.3.0` (`-std=c11 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`) against real Linux `<linux/seccomp.h>`, `<linux/filter.h>`, and `<linux/audit.h>` headers in WSL2 Ubuntu (transported in-memory via Base64-Tar over `wsl -d Ubuntu -- bash -s` for `0 WinError 32` handle locks) or natively on Linux CI. Evaluates all `16/16` C11 seccomp golden vectors (`V097`–`V112`) directly from `artifacts/golden_vectors.json` AND verifies live kernel `prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, ...)` acceptance inside a forked child (`kernel_seccomp_install_smoke = true`).

## 4. Modeling Boundaries & Explicit Assumptions

1. **Deterministic Host Memory & Single-Threaded Split-Ring Snapshot:** Lean models for `P1` (`GuestMemory`) and `P2`–`P3` (`VirtioChain`, `VirtioIndirectWrap`) verify sequential descriptor traversal, `u64`/`u16` arithmetic wraparound, power-of-two ring sizing, non-nested indirect tables, and disjoint guest address mappings on an atomic snapshot of guest memory. Concurrent guest-vCPU TOC/TOU descriptor mutation during host reads is out of scope of the sequential split-ring model; Firecracker relies on `vm-memory` volatile/atomic accesses (`VolatileSlice`) for concurrent guest-shared pages.
2. **Classic-BPF Instruction Subset:** Lean `SeccompRateLimiter.lean` and `c_seccomp_harness/seccomp_bpf_parity.c` formalize Firecracker's exact `seccompiler` allowlist filter topology (`BPF_LD | BPF_W | BPF_ABS` on `arch`/`nr`, `BPF_JMP | BPF_JEQ | BPF_K`, and `BPF_RET | BPF_K` with `SECCOMP_RET_ALLOW` / `SECCOMP_RET_KILL_PROCESS`). Argument-value filtering (`seccomp_data.args[0..5]`) and Linux kernel JIT translation from cBPF to native machine code are outside the proved cBPF semantics; live kernel filter acceptance is smoke-tested via `PR_SET_SECCOMP` in a forked child.
3. **Firecracker Production `default_action: "trap"` vs. Strict Kill Policy:** Live audit guard `S09_FIRECRACKER_SECCOMP_JSON_FAIL_CLOSED` confirms all 4 thread filters in `third_party/firecracker/resources/seccomp/x86_64-unknown-linux-musl.json` configure fail-closed `default_action: "trap"` (`SECCOMP_RET_TRAP`, delivering fatal `SIGSYS` to terminate the jailed process while preserving diagnostics); our formal P4 model certifies the strictly fail-closed `SECCOMP_RET_KILL_PROCESS` policy (and `SECCOMP_RET_TRAP` is likewise non-`ALLOW`).
4. **Exact Nanosecond `TokenBucket` Arithmetic:** Lean `TokenBucketModel` models `TokenBucket::{new_with_clock, auto_replenish, force_replenish, reduce}` over exact `Nat` nanosecond elapsed intervals matching Firecracker's `1_000_000` ns/ms conversion and saturating capacity clamps (`0 <= budget <= size`, `0 <= burst <= initialBurst`), abstracting OS `CLOCK_MONOTONIC` jitter.
5. **Pinned Upstream Commits:** All theorems, parity checks, and live surface guards apply strictly to `vm-memory@4837300812be77e9071b3cf0abeaa6c8390a6431` (`0.18.0`), `vm-virtio@87bf424736548126983c278b0d49a7b061e38b12` (`virtio-queue 0.18.0`), `firecracker@4c4355622379786165d92128ee3c452cc8362fd1` (`vmm 0.1.0`), and `ConstellationCore v3.0.0`.
