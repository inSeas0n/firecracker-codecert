<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="FirecrackerCodeCert v1.0.0: Pure-Init Lean 4.37.0, Safe Rust & Linux C11 Verification Suite for rust-vmm and AWS Firecracker" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Operating Systems · Open Source Formal Verification](https://jordanendres.com) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25448872) · [`wasmtime-codecert`](https://github.com/inSeas0n/wasmtime-codecert) · [`rustls-codecert`](https://doi.org/10.5281/zenodo.25451905) · [`hyper-codecert`](https://doi.org/10.5281/zenodo.25638132) · [Agent Index](llms.txt) · [Security Policy](SECURITY.md)
<!-- fleet:constellation:end -->

# FirecrackerCodeCert: Pure-Init Lean 4.37.0, Safe Rust & Linux C11 Formal Verification Suite for `rust-vmm` (`vm-memory`, `virtio-queue`) and AWS Firecracker

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![Palomar 5/5](https://img.shields.io/badge/Palomar-5%2F5%20%2B%20K6-0D7A44)](comparator.json)
[![Dual Parity](https://img.shields.io/badge/Rust%20%2B%20C11%20Parity-128%2F128%20(r%3D1.0)-7C3AED)](artifacts/golden_vectors.json)
[![BugInjection](https://img.shields.io/badge/TempDir%20Bugs-4%2F4%20Caught-0D7A44)](artifacts/rc_cve_reintro_receipt.json)
[![Dual TCB](https://img.shields.io/badge/Tier--1%20Dual%20TCB-1.7430%25-C5221F)](docs/TRUSTED_BASE.md)
[![License](https://img.shields.io/badge/License-MIT%20%7C%20CC0%20%7C%20CC--BY--4.0-465366)](LICENSE)

Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`) real-code formal verification and dual-engine `C3/A` Diffo `BugInjection` suite targeting **`rust-vmm/vm-memory`** (`0.18.0`, `4837300`), **`rust-vmm/vm-virtio`** (`virtio-queue 0.18.0`, `87bf424`), and **`firecracker-microvm/firecracker`** (`vmm 0.1.0`, `4c43556`). Natively consumes verbatim vendored **`ConstellationCore v3.0.0`** across 8 canon pillars (`36` refs, `0` duplicate candidates), certifies `128/128` golden vectors across `#![forbid(unsafe_code)]` Rust (`112/112`, `r = 1.0`) and Linux GCC `13.3.0` ASan+UBSan C11 (`16/16` + live kernel `PR_SET_SECCOMP`), and catches `4/4` isolated TempDir isolation mutants.

## Key Verified Results (`0 B` GPU)

| Gate | Measured Result | Artifact / Command |
| :--- | :--- | :--- |
| **Lean 4.37.0 Proof Tower (`lean/`)** | **79 / 79** Lake jobs (`30` positive modules: `29` project + `1` vendored `ConstellationCore v3.0.0`), **59** audited public theorems (`42 []`, `17 [propext]`, `0` choice/`Quot.sound`/`sorryAx`) | `cd lean && lake build` · [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar `Challenge.lean` 5-Kernel + K6** | **5 / 5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), **44** `example`s, **44** `#guard_msgs` pins (`29 []`, `15 [propext]`), Kernel #6 `PASS_TRUSTED_CLOSURE` (`0` smuggled) | [`comparator.json`](comparator.json) · [`lean/Challenge.lean`](lean/Challenge.lean) |
| **Dual-Engine Live `C3/A` Diffo Parity** | **128 / 128** Lean-emitted vectors (`64` accept + `64` reject; `32` per pillar): **112 / 112** `#![forbid(unsafe_code)]` Rust (`r = 1.0`, `0` unsafe) + **16 / 16** Linux C11 ASan+UBSan (`kernel_seccomp_install_smoke = true`) | [`artifacts/rust_parity_receipt.json`](artifacts/rust_parity_receipt.json) · [`artifacts/c11_parity_receipt.json`](artifacts/c11_parity_receipt.json) |
| **`BugInjection/` & Isolated TempDir Reintro** | **4 / 4** constructive disproofs (`0 sorry`, `BugInjection.all_four_bugs_disproved`, dynamic `BugInjection.liveBugSlots_all_pass`) + **4 / 4 `PASS_BUG_CAUGHT`** in isolated `TemporaryDirectory()` (`live_repo_unchanged = true`, `0 WinError 32`) | [`artifacts/rc_cve_reintro_receipt.json`](artifacts/rc_cve_reintro_receipt.json) · [`patches/`](patches/) |
| **Anti-Goodhart Dual TCB (`43` Code Files)** | **Tier-1:** `113` LOC (**`1.7430%`** `<= 5.00%` of `6,483` project LOC; transitive `2.4371%`) · **Tier-2:** `811` · **Proofs:** `1,953` · **Safe Host:** `3,606` · **Vendor (`22,500`):** excluded (`28,983` full, `0.3899%`) | [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) · [`artifacts/trust_boundary_report.json`](artifacts/trust_boundary_report.json) |
| **Negative Controls & Live Surface Audit** | **6 / 6** lowercase `lean/neg/neg_01..06_*.lean` refutations (`rc = 1`); **27 / 27** `trust_audit` self-tests; **10 / 10** live surface guards (`23` pinned files, `0` unpatched defects) | [`scripts/verify_all.py`](scripts/verify_all.py) · [`docs/REPORT.md`](docs/REPORT.md) |

## Four Host-Isolation Pillars (`P1`–`P4`) & `BugInjection/` Controls (`M1`–`M4`)

| ID | Target & Fault Class | Pillar | Certified Headline Theorem (`<= {propext}`) | Canonical `WITNESS_*` Token (`4/4` Caught) |
| :---: | :--- | :---: | :--- | :--- |
| `M1` | `vm-memory` `checked_add` -> `wrapping_add` GPA overrun | `P1` | `FirecrackerCodeCert.Proofs.GuestMemory.evalGuestRange_safe` | `WITNESS_M1_VMMEM_WRAPPING_GPA_ADD` |
| `M2` | `virtio-queue` dropped `ttl` decrement / ring cycle | `P2` | `FirecrackerCodeCert.Proofs.VirtioChain.evalDescChain_safe` | `WITNESS_M2_VIRTIO_DROP_CHAIN_TTL_CYCLE` |
| `M3` | `virtio-queue` allowed nested `VRING_DESC_F_INDIRECT` | `P3` | `FirecrackerCodeCert.Proofs.VirtioIndirectWrap.evalIndirectWrap_safe` | `WITNESS_M3_VIRTIO_ALLOW_NESTED_INDIRECT` |
| `M4` | C11 seccomp unlisted fallback `ALLOW` + Firecracker `TokenBucket` overflow | `P4` | `FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalSeccompRate_safe` | `WITNESS_M4_SECCOMP_AND_BUCKET_OVERFLOW` |

End-to-end compositional crown: `FirecrackerCodeCert.Proofs.Compositional.firecracker_end_to_end_crown` with concrete non-vacuity inhabitant `FirecrackerCodeCert.Proofs.Compositional.firecracker_crown_inhabited`.

## Quick Local Verification (`0 B` GPU)

```powershell
# Run from the repository root (firecracker-codecert/)
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:HIPPO_TELEMETRY = '0'; $env:CONNECTOME_DISABLE_LEDGER = '1'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'
Push-Location lean; lake build; Pop-Location
python scripts/pin_upstream.py --verify
python scripts/trust_audit.py self-test
python scripts/verify_all.py --strict
uv run --no-project --with pytest pytest tests/ -v -p no:cacheprovider
```

## Attribution, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))
- **AI Verification Assistance:** Developed with AI assistance from **Gemini 4 Neon (XHigh)**; all Lean `4.37.0` proofs, disproofs, negative controls, `#![forbid(unsafe_code)]` Rust and Linux C11 ASan+UBSan parity checks, isolated TempDir `BugInjection` runs, Kernel #6 closure audit, and `5/5` kernel replays were independently machine-verified.
- **Licenses:** Code: [`MIT`](LICENSE) · Data & receipts: [`CC0-1.0`](LICENSE-DATA-CC0) · Documentation: [`CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0). Pinned upstream crates retain their upstream licenses (`Apache-2.0 OR BSD-3-Clause`, `Apache-2.0 AND BSD-3-Clause`, `Apache-2.0`).
- **Affiliation Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by AWS, Amazon, the Firecracker maintainers, the `rust-vmm` project, OASIS, Google LLC, Google DeepMind, or Alphabet Inc.
