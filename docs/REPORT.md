# FirecrackerCodeCert v1.0.0: Pure-`Init` Lean 4.37.0, Safe Rust & Linux C11 Formal Verification of `rust-vmm` and AWS Firecracker MicroVM Isolation

**Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))  
**AI Verification Assistance:** Gemini 4 Neon (XHigh)  
**Target Stack (Pinned Read-Only):**
- `rust-vmm/vm-memory` `0.18.0` — commit `4837300812be77e9071b3cf0abeaa6c8390a6431` (`Apache-2.0 OR BSD-3-Clause`)
- `rust-vmm/vm-virtio` (`virtio-queue 0.18.0`) — commit `87bf424736548126983c278b0d49a7b061e38b12` (`Apache-2.0 AND BSD-3-Clause`)
- `firecracker-microvm/firecracker` (`vmm 0.1.0` & `seccompiler`) — commit `4c4355622379786165d92128ee3c452cc8362fd1` (`Apache-2.0`)
- Shared Canon: `ConstellationCore v3.0.0` (DOI [`10.5281/zenodo.25448872`](https://doi.org/10.5281/zenodo.25448872), verbatim vendored, SHA-256 `0913be806d54483676e3aad9579486d5737421653eecd404dbee34c8b7ff178e`)

> **Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by Amazon Web Services (AWS), Amazon, the Firecracker maintainers, the `rust-vmm` project, OASIS, Google LLC, Google DeepMind, or Alphabet Inc.

---

## 1. Executive Summary

`FirecrackerCodeCert v1.0.0` is a Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, axioms strictly `<= {propext}`), `#![forbid(unsafe_code)]` Rust, and Linux C11 ASan+UBSan formal verification and `BugInjection` disproof suite targeting the four foundational host-isolation boundaries of AWS Firecracker MicroVMs [1] and its underlying `rust-vmm` crates (`vm-memory` [5], `virtio-queue` [6], and Firecracker `rate_limiter`/`seccompiler` [7]):

1. **Pillar `P1` — Guest Memory Wrap-Free Containment (`vm-memory`):** Checked `u64` address arithmetic (`checked_add`, `checked_sub`), half-open region containment (`regionBase <= addr < regionBase + regionLen` and `addr + len <= regionBase + regionLen`, matching `vm-memory`'s `check_address` even for `len = 0`), pairwise region disjointness, and page-aligned guest mmap bounds preventing `u64` wraparound and host-heap overrun.
2. **Pillar `P2` — VirtIO Split-Ring TTL-Bounded Descriptor Traversal (`virtio-queue`):** Universal step-count termination of `DescriptorChain` traversal within `<= queue_size` steps via strict TTL budget decrement and `< 2^32` cumulative byte accumulation [2], paired with universal rejection of out-of-bounds heads and index-0 self-loops plus concrete multi-node cycle witnesses (`M2` and vectors `V049`–`V053`).
3. **Pillar `P3` — VirtIO 1.2 Non-Nested Indirect Tables & `u16` Avail-Ring Wrap Safety (`virtio-queue`):** Non-empty, 16-byte-aligned, capacity-bounded indirect tables forbidding nested `VRING_DESC_F_INDIRECT` flags, `u16` wrapping distance `avail.wrapping_sub(next_avail) <= queue_size` across `65535 -> 0` (certified by `evalIndirectWrap_safe`), and power-of-two `queue_size <= 32768` validation (certified separately by `validQueueSize_sound`) [2].
4. **Pillar `P4` — Seccomp-BPF Default-Kill & TokenBucket Conservation (`firecracker`):** Classic-BPF bytecode execution over `struct seccomp_data` enforcing `SECCOMP_RET_KILL_PROCESS` on any `AUDIT_ARCH` mismatch or unlisted syscall [3], composed with Firecracker `TokenBucket` burst/refill capacity clamps (`0 <= budget <= size`, `0 <= burst <= initialBurst`).
5. **Pillar `P5` — Compositional End-to-End MicroVM Isolation Crown & Anti-Goodhart Dual-TCB:** End-to-end conjunction across `P1`–`P4`, constructive non-vacuity inhabitation, `ConstellationCore v3.0.0` bridges across 8 canon pillars (`36` refs, `0` duplicate candidates), and machine-checked dominance of the vendor-excluded Tier-1 TCB gate.

### Key Measured Verification Outcomes (`0 B` GPU)

| Verification Gate | Result | Evidence |
| :--- | :--- | :--- |
| **Pure-`Init` Lean `4.37.0` Proof Tower** | `79/79` Lake jobs (`30` positive modules: `29` project + `1` vendored `ConstellationCore v3.0.0`), **59** audited public theorems (`42 []`, `17 [propext]`, `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`) | `lean/VerifyAxioms.lean` |
| **Palomar `Challenge.lean` 5-Kernel + K6** | **5 / 5 kernels** `KERNEL_PARANOID` (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), **44** `example`s, **44** `#guard_msgs` pins (`29 []`, `15 [propext]`), Kernel #6 `PASS_TRUSTED_CLOSURE` (`0` smuggled) | `comparator.json`, `lean/Challenge.lean` |
| **Dual-Engine Live `C3/A` Diffo Parity** | **128 / 128** Lean-emitted vectors (`64` accept + `64` reject; `32` per pillar): **112 / 112** Safe Rust (`#![forbid(unsafe_code)]`, `pearson_r = 1.0`, `0` unsafe) + **16 / 16** Linux C11 GCC `13.3.0` ASan+UBSan (`kernel_seccomp_install_smoke = true`) | `artifacts/golden_vectors.json`, `artifacts/rust_parity_receipt.json`, `artifacts/c11_parity_receipt.json` |
| **`BugInjection/` & TempDir Reintro** | **4 / 4** constructive disproofs (`0 sorry`, `BugInjection.all_four_bugs_disproved`, dynamic `BugInjection.liveBugSlots_all_pass`) + **4 / 4 `PASS_BUG_CAUGHT`** in isolated `TemporaryDirectory()` (`live_repo_unchanged = true`, `0 WinError 32`) | `artifacts/rc_cve_reintro_receipt.json`, `patches/m01..m04_*.diff` |
| **Anti-Goodhart Dual-TCB (`43` Files)** | **Tier-1:** `113` LOC (**`1.7430%`** `<= 5.00%` of `6,483` project LOC; transitive closure `158` LOC = `2.4371%`) · **Full Repo (`+ 22,500` vendor):** `28,983` LOC (`0.3899%`); `rc trust-audit boundary` `beta_audit = 0.0000%` | `artifacts/trust_boundary_report.json`, `docs/TRUSTED_BASE.md` |
| **Negative Controls & Live Audit** | **6 / 6** lowercase `lean/neg/neg_01..06_*.lean` fail (`rc = 1`, genuine kernel refutations); **27 / 27** `trust_audit` self-tests; **10 / 10** live upstream surface guards (`23` pinned files, **`0` unpatched defects**, `auto_embargo_latched = false`) | `artifacts/live_audit_report.json`, `scripts/verify_all.py` |

---

## 2. Formal Architecture & Per-Module Axiom Accounting

Every theorem statement in `Challenge.lean` references solely `Init`, `ConstellationCoreSingle` (vendored canon), `FirecrackerCodeCert.Spec.*`, and (for disproofs) `BugInjection.*`. Zero definitions exist inside `FirecrackerCodeCert/Proofs/*.lean`, yielding Kernel #6 `PASS_TRUSTED_CLOSURE` (`smuggled_outside_tier1_count = 0`). Tier-1 predicates in `SecuritySpec.lean` bind output fields directly to input arguments across all four pillars so constant stubs cannot satisfy Tier-1.

### 2.1 Complete Per-Module Axiom Split (`lean/VerifyAxioms.lean` — 59 Audited Public Theorems)

| Module | Audited Public Theorems | Zero-Axiom `[]` | `[propext]` | `Classical.choice` / `Quot.sound` / `sorryAx` |
| :--- | :---: | :---: | :---: | :---: |
| `FirecrackerCodeCert.Proofs.GuestMemoryProofs` | 8 | 5 | 3 | 0 |
| `FirecrackerCodeCert.Proofs.VirtioChainProofs` | 10 | 10 | 0 | 0 |
| `FirecrackerCodeCert.Proofs.VirtioIndirectWrapProofs` | 8 | 5 | 3 | 0 |
| `FirecrackerCodeCert.Proofs.SeccompRateLimiterProofs` | 9 | 4 | 5 | 0 |
| `FirecrackerCodeCert.Proofs.Compositional` | 6 | 3 | 3 | 0 |
| `FirecrackerCodeCert.Spec.VectorSchema` | 3 | 2 | 1 | 0 |
| `BugInjection` (`M1`–`M4` + `BugInjection.All`) | 15 | 13 | 2 | 0 |
| **Total (`lean/VerifyAxioms.lean`)** | **59** | **42** | **17** | **0** |

`lean/Challenge.lean` restates **44** anonymous headline `example`s paired with **44** `#guard_msgs (whitespace := lax) in #print axioms` pins (`29` zero-axiom `[]`, `15` `[propext]`, `0` other axioms).

### 2.2 Pillar-by-Pillar Headline Theorems

- **Pillar `P1` (`GuestMemoryProofs.lean`):**
  - `FirecrackerCodeCert.Proofs.GuestMemory.checkedAddU64_eq_some_iff` (`[]`) and `FirecrackerCodeCert.Proofs.GuestMemory.checkedAddU64_overflow_none` (`[]`) certify exact `u64` overflow rejection (`addr + len < 2^64`).
  - `FirecrackerCodeCert.Proofs.GuestMemory.evalGuestRange_safe` (`[propext]`) proves that every accepted guest memory access satisfies the Tier-1 specification `GuestAddrWrapFreeContainment` (`regionBase <= addr < regionBase + regionLen`, `addr + len <= regionBase + regionLen < 2^64`, matching `vm-memory`'s half-open `check_address` even when `len = 0`).
  - `FirecrackerCodeCert.Proofs.GuestMemory.checkTwoRegionsDisjoint_sound` (`[]`), `FirecrackerCodeCert.Proofs.GuestMemory.checkAlignedGuestMmap_sound` (`[propext]`), `FirecrackerCodeCert.Proofs.GuestMemory.guestMemObsSys_all_reachable_safe` (`[propext]`), and `FirecrackerCodeCert.Proofs.GuestMemory.guestMemObsSys_accessCount_mono` (`[]`) establish pairwise region non-overlap, `ConstellationCore.MemLayout` alignment soundness, and multi-step `ConstellationCore.Protocol.ObsSys` reachability invariance.
- **Pillar `P2` (`VirtioChainProofs.lean` — 100% Zero-Axiom `[]`):**
  - `FirecrackerCodeCert.Proofs.VirtioChain.walkDescChain_steps_le_queueSize` (`[]`) and `FirecrackerCodeCert.Proofs.VirtioChain.walkDescChain_bytes_lt_u32` (`[]`) universally prove strict TTL termination (`<= queue_size` steps) and `u32` cumulative length freedom from overflow.
  - `FirecrackerCodeCert.Proofs.VirtioChain.walkDescChain_oob_head_fails` (`[]`) and `FirecrackerCodeCert.Proofs.VirtioChain.walkDescChainAux_self_loop_false` (`[]`) universally prove fail-closed rejection of out-of-bounds heads and index-0 self-loops; multi-node descriptor cycles (`2`-cycle, `3`-cycle, `4`-cycle, lasso-tail) are constructively exercised via `M2` and golden reject vectors `V049`–`V053`.
  - `FirecrackerCodeCert.Proofs.VirtioChain.evalDescChain_safe` (`[]`), `FirecrackerCodeCert.Proofs.VirtioChain.evalTableChain_safe` (`[]`), `FirecrackerCodeCert.Proofs.VirtioChain.virtioChainObsSys_all_reachable_safe` (`[]`), and `FirecrackerCodeCert.Proofs.VirtioChain.virtioChainObsSys_chainsProcessed_mono` (`[]`) establish input-output-bound Tier-1 `VirtioDescChainAcyclicBounded` and multi-step `ObsSys` invariance.
- **Pillar `P3` (`VirtioIndirectWrapProofs.lean`):**
  - `FirecrackerCodeCert.Proofs.VirtioIndirectWrap.wrappingSubU16_lt_u16` (`[]`), `FirecrackerCodeCert.Proofs.VirtioIndirectWrap.wrappingSubU16_self` (`[propext]`), and `FirecrackerCodeCert.Proofs.VirtioIndirectWrap.wrappingSubU16_wrap_boundary` (`[]`) prove exact modulo-`65536` wraparound arithmetic across `65535 -> 0`.
  - `FirecrackerCodeCert.Proofs.VirtioIndirectWrap.validQueueSize_sound` (`[propext]`) separately certifies power-of-two `0 < queueSize <= maxSize <= 32768`; `FirecrackerCodeCert.Proofs.VirtioIndirectWrap.checkIndirectTable_sound` (`[propext]`), `FirecrackerCodeCert.Proofs.VirtioIndirectWrap.checkIndirectTable_rejects_nested` (`[]`), `FirecrackerCodeCert.Proofs.VirtioIndirectWrap.checkIndirectTable_rejects_already_indirect` (`[]`), and `FirecrackerCodeCert.Proofs.VirtioIndirectWrap.evalIndirectWrap_safe` (`[]`) certify input-output-bound VirtIO 1.2 non-nested indirect table validation and `u16` avail-ring wrap safety.
- **Pillar `P4` (`SeccompRateLimiterProofs.lean`):**
  - `FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalCompiledSeccomp_exact` (`[propext]`), `FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalCompiledSeccomp_wrong_arch_kills` (`[propext]`), and `FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalCompiledSeccomp_unlisted_kills` (`[propext]`) prove exact bytecode semantics of compiled classic-BPF seccomp filters, unconditionally returning `SECCOMP_RET_KILL_PROCESS` on wrong `AUDIT_ARCH` or unlisted syscalls.
  - `FirecrackerCodeCert.Proofs.SeccompRateLimiter.tokenBucketClamp_le_cap` (`[]`, consuming `ConstellationCore.CoopProof.natMin`), `FirecrackerCodeCert.Proofs.SeccompRateLimiter.tokenBucketAutoReplenish_bounded` (`[]`), `FirecrackerCodeCert.Proofs.SeccompRateLimiter.tokenBucketForceReplenish_bounded` (`[]`), and `FirecrackerCodeCert.Proofs.SeccompRateLimiter.tokenBucketReduce_bounded` (`[]`) prove capacity conservation (`budget <= size`, `burst <= initialBurst`).
  - `FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalSeccompRate_safe` (`[propext]`) and `FirecrackerCodeCert.Proofs.SeccompRateLimiter.seccomp_layer_restriction_monotone` (`[propext]`) establish Tier-1 `SeccompBpfDefaultKillAndTokenConservation` and `ConstellationCore.OSKernel` monotone rights restriction.
- **Pillar `P5` (`Compositional.lean` & `VectorSchema.lean`):**
  - `FirecrackerCodeCert.Proofs.Compositional.firecracker_end_to_end_crown` (`[propext]`), `FirecrackerCodeCert.Proofs.Compositional.firecracker_crown_inhabited` (`[propext]`), `FirecrackerCodeCert.Proofs.Compositional.antiGoodhart_dualTcb_dominates` (`[]`), `FirecrackerCodeCert.Proofs.Compositional.antiGoodhart_gaming_control_rejected` (`[]`), `FirecrackerCodeCert.Proofs.Compositional.firecracker_bugcert_dual_tcb_bridge` (`[]`), and `FirecrackerCodeCert.Proofs.Compositional.firecracker_memLayout_trustedClosure_bridge` (`[propext]`).
  - `FirecrackerCodeCert.Spec.allGoldenVectors_length` (`[propext]`), `FirecrackerCodeCert.Spec.allGoldenVectors_accept_count` (`[]`), and `FirecrackerCodeCert.Spec.allGoldenVectors_parity_certified` (`[]`) formally certify all `128` golden vectors (`64` accept + `64` reject).

---

## 3. Non-Vacuity (`BugInjection/`) & Isolated `TemporaryDirectory()` Reintroduction

To guarantee our Tier-1 specifications are non-vacuous and catch real host-isolation regressions, we pair four Lean constructive disproofs (`BugInjection.all_four_bugs_disproved`, `BugInjection.all_four_bugs_nonvacuous`, and `BugInjection.liveBugSlots_all_pass` — which dynamically evaluates all clean-vs-buggy witness predicates including independent seccomp-BPF and `TokenBucket` sub-clauses for slot 4) with four surgical unified `.diff` mutations executed strictly inside disposable `TemporaryDirectory()` clones via `rc trust-audit cve-reintro` or standalone `python scripts/run_cve_reintro.py` (`live_repo_unchanged = true`):

| Mutant | Target Surface | Lean Disproof (`0 sorry`, `[]`) | Unified Patch | Isolated TempDir Result & Witness Token |
| :---: | :--- | :--- | :--- | :--- |
| `M1` | `vm-memory` `GuestAddress::checked_add` -> `wrapping_add` | `BugInjection.Mutants.M1_VmMemWrappingGpaAdd.buggy_not_safe` | `patches/m01_vmmem_wrapping_gpa_add.diff` | `PASS_BUG_CAUGHT` (`WITNESS_M1_VMMEM_WRAPPING_GPA_ADD`) |
| `M2` | `virtio-queue` `DescriptorChain` drops `ttl -= 1` decrement | `BugInjection.Mutants.M2_VirtioDropChainTtlCycle.buggy_not_safe` | `patches/m02_virtio_drop_chain_ttl_cycle.diff` | `PASS_BUG_CAUGHT` (`WITNESS_M2_VIRTIO_DROP_CHAIN_TTL_CYCLE`) |
| `M3` | `virtio-queue` `DescriptorChain` drops nested `VRING_DESC_F_INDIRECT` check | `BugInjection.Mutants.M3_VirtioAllowNestedIndirect.buggy_not_safe` | `patches/m03_virtio_allow_nested_indirect.diff` | `PASS_BUG_CAUGHT` (`WITNESS_M3_VIRTIO_ALLOW_NESTED_INDIRECT`) |
| `M4` | C11 seccomp unlisted-syscall fallback `KILL_PROCESS` -> `ALLOW` (mirrored via mutated `execSeccompBpf` in Lean) + upstream Firecracker `TokenBucket::force_replenish` drops `self.size` clamp | `BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow.buggy_not_safe` | `patches/m04_seccomp_default_allow_and_bucket_overflow.diff` | `PASS_BUG_CAUGHT` (`WITNESS_M4_SECCOMP_AND_BUCKET_OVERFLOW` — both C11 ASan+UBSan and Rust hunks verified) |

---

## 4. Dual-Engine Live Parity (`128` Golden Vectors), Standalone Reproducibility & Live Upstream Audit

1. **Deterministic Lean Vector Emission:** `lake exe emit_golden_vectors --stdout` emits `artifacts/golden_vectors.json` (`41,374` bytes, pure LF, `128` vectors: `32` per pillar across `P1`–`P4`, `64` accept + `64` reject, including `V030` `p1_rej_zero_len_at_exclusive_end`), verified byte-identical in `tests/test_diffo_golden_parity.py`.
2. **Windows-Native `#![forbid(unsafe_code)]` Rust Parity (`112/112`, `r = 1.0`):** `rust_harness/tests/golden_vectors_parity.rs` parses `artifacts/golden_vectors.json` directly (`0` hardcoded tables) and achieves `112/112` bit-exact parity across `P1` (`vm-memory` direct crate), `P2`–`P3` (`virtio-queue` verbatim extracted), and `P4` (Firecracker `TokenBucket` verbatim extracted, `V113`–`V128` at `elapsed_ns = 0`), with `zero_day_embargo_triggered = false`.
3. **Linux C11 ASan+UBSan Seccomp-BPF Parity (`16/16` + Live Kernel Smoke):** `c_seccomp_harness/seccomp_bpf_parity.c` (a standalone C11 Linux `<linux/seccomp.h>`/`<linux/filter.h>` reference oracle matching Firecracker `seccompiler`'s filter architecture) compiles cleanly under `gcc 13.3.0 -std=c11 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined`, matches all `16/16` `P4` seccomp vectors (`V097`–`V112`), and verifies live `prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, ...)` acceptance inside a forked child (`kernel_seccomp_install_smoke = true`).
4. **Planted Tampered-Mutant Controls & Standalone Runners:** `tests/test_diffo_golden_parity.py` flips BOTH `lean_accept` and `expected_accept` on live Rust vector `V001` and live C11 vector `V097`, verifying both harnesses fail loudly with `FAIL_PARITY_MISMATCH` (`rust=true` / `c11=true`). External reviewers can reproduce the Dual-TCB audit and isolated TempDir mutant suite directly without extra tooling via `python scripts/trust_audit.py boundary --pretty`, `python scripts/trust_audit.py self-test`, and `python scripts/run_cve_reintro.py`.
5. **Live Upstream Surface Audit (`0` Unpatched Defects):** `scripts/audit_live_firecracker.py` inspects all 10 isolation guards (`S01`–`S10`) across the 23 SHA-256-pinned upstream files and confirms `10/10` pass (`unpatched_findings = 0`, `auto_embargo_latched = false`). No unpatched live upstream vulnerability was discovered in the audited surface; our defensive disclosure protocol (`SECURITY.md`) remains in standby with verbatim AWS Firecracker and `rust-vmm` security contacts.

---

## 5. References

1. Alexandru Agache, Marc Brooker, Andreea Florescu, Alexandra Iordache, Anthony Liguori, Rolf Neugebauer, Phil Piwonka, and Diana-Maria Popa. *Firecracker: Lightweight Virtualization for Serverless Applications*. In Proceedings of the 17th USENIX Symposium on Networked Systems Design and Implementation (NSDI '20), pages 419–434, February 2020. <https://www.usenix.org/conference/nsdi20/presentation/agache>
2. OASIS Open. *Virtual I/O Device (VIRTIO) Version 1.2 Committee Specification 01*, July 2022. <https://docs.oasis-open.org/virtio/virtio/v1.2/virtio-v1.2.html>
3. The Linux Kernel Documentation. *Seccomp BPF (SECure COMPuting with filters)*. <https://docs.kernel.org/userspace-api/seccomp_filter.html>
4. Jordan D. Endres. *ConstellationCore v3.0.0: Shared Pure-Init Lean 4 Verification Canon*. Zenodo, DOI [`10.5281/zenodo.25448872`](https://doi.org/10.5281/zenodo.25448872).
5. `rust-vmm` Contributors. *`vm-memory` (v0.18.0, commit `4837300812be77e9071b3cf0abeaa6c8390a6431`)*. GitHub repository: <https://github.com/rust-vmm/vm-memory>
6. `rust-vmm` Contributors. *`vm-virtio` / `virtio-queue` (v0.18.0, commit `87bf424736548126983c278b0d49a7b061e38b12`)*. GitHub repository: <https://github.com/rust-vmm/vm-virtio>
7. Amazon Web Services & Firecracker Contributors. *AWS Firecracker MicroVM VMM (`vmm 0.1.0` & `seccompiler`, commit `4c4355622379786165d92128ee3c452cc8362fd1`)*. GitHub repository: <https://github.com/firecracker-microvm/firecracker>
