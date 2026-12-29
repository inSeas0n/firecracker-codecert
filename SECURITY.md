# Security Policy (`FirecrackerCodeCert`)

## Scope & Defensive Posture

`FirecrackerCodeCert` is an independent Pure-`Init` Lean `4.37.0`, `#![forbid(unsafe_code)]` Rust,
and Linux C11 ASan+UBSan formal verification and `BugInjection/` non-vacuity campaign targeting
read-only pinned commits of:

- [`rust-vmm/vm-memory`](https://github.com/rust-vmm/vm-memory) (`0.18.0`, commit `4837300812be77e9071b3cf0abeaa6c8390a6431`, `Apache-2.0 OR BSD-3-Clause`)
- [`rust-vmm/vm-virtio`](https://github.com/rust-vmm/vm-virtio) (`virtio-queue 0.18.0`, commit `87bf424736548126983c278b0d49a7b061e38b12`, `Apache-2.0 AND BSD-3-Clause`)
- [`firecracker-microvm/firecracker`](https://github.com/firecracker-microvm/firecracker) (`vmm 0.1.0`, commit `4c4355622379786165d92128ee3c452cc8362fd1`, `Apache-2.0`)

- **Zero Unpatched Live Security Vulnerabilities Reported:** All audited isolation invariants
  (`P1` guest-memory `u64` wrap-free containment, `P2` VirtIO split-ring TTL acyclicity, `P3`
  VirtIO 1.2 indirect non-nesting and `u16` avail-ring wrap bounds, `P4` Firecracker seccomp-BPF
  fail-closed policy and `TokenBucket` capacity/burst conservation) pass `10/10` live surface
  checks (`unpatched_findings = 0`, `auto_embargo_latched = false`) and `128/128` live parity
  vectors (`zero_day_embargo_triggered = false`).
- **Defensive-Only Witnesses:** All `patches/m01..m04_*.diff` files inject synthetic guard
  regressions strictly inside disposable `TemporaryDirectory()` copies via
  `scripts/run_cve_reintro.py` (`live_repo_unchanged = true`) to falsify vacuous proofs. Zero
  crash/DoS exploit payloads or weaponized inputs exist in this repository.

## Reporting a Vulnerability in Upstream AWS Firecracker or `rust-vmm`

If a future run of `scripts/audit_live_firecracker.py` or parity harnesses trips
`auto_embargo_latched = true` or `zero_day_embargo_triggered = true`:

1. **Hold Strict Local Embargo:** Keep the finding strictly local (`0` public issues, `0` public
   PRs, `0` `git push` until coordinated disclosure concludes).
2. **Report Privately to Upstream:**
   - **AWS Firecracker** (verbatim upstream policy): Notify AWS/Amazon Security via the
     [AWS Vulnerability Reporting Page](https://aws.amazon.com/security/vulnerability-reporting/)
     or directly via email to `aws-security@amazon.com`. Do not create a public GitHub issue.
   - **`rust-vmm/vm-memory`**: `https://github.com/rust-vmm/vm-memory/security/advisories`
   - **`rust-vmm/vm-virtio` (`virtio-queue`)**: `https://github.com/rust-vmm/vm-virtio/security/advisories`

## Reporting a Proof or Harness Defect in `FirecrackerCodeCert`

For soundness bugs, TCB scanner bypasses, or reproducibility issues in `FirecrackerCodeCert` itself,
contact **Jordan D. Endres** (`jdendres93@gmail.com`, ORCID `0009-0007-1081-324X`,
`https://jordanendres.com`).

Independent personal research; not affiliated with, endorsed by, or sponsored by Amazon Web Services
(AWS), Amazon.com, Inc., the Firecracker maintainers, the rust-vmm maintainers, Google LLC,
Google DeepMind, or Alphabet Inc.
