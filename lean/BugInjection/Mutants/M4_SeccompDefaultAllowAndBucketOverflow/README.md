# BugInjection M4: Seccomp-BPF Default-Allow & Firecracker `TokenBucket` Overflow

- **Targets:** `c_seccomp_harness/seccomp_bpf_parity.c` &
  `third_party/firecracker/src/vmm/src/rate_limiter/mod.rs` (`TokenBucket::force_replenish`)
- **Patch:** `patches/m04_seccomp_default_allow_and_bucket_overflow.diff`
- **Canonical Witness Token:** `WITNESS_M4_SECCOMP_AND_BUCKET_OVERFLOW`
- **Lean Disproof:** `BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow.buggy_not_safe` (`0 sorry`)
- **Mechanism:** Dual-hunk regression weakening the unlisted-syscall default fallback in
  `c_seccomp_harness/seccomp_bpf_parity.c` (`compile_firecracker_seccomp_bpf`) from
  `SECCOMP_RET_KILL_PROCESS` to `SECCOMP_RET_ALLOW` AND dropping `std::cmp::min(..., self.size)`
  in `third_party/firecracker/src/vmm/src/rate_limiter/mod.rs` (`TokenBucket::force_replenish`).
  Both hunks are independently executed and verified at runtime (C11 ASan+UBSan + Safe Rust).
