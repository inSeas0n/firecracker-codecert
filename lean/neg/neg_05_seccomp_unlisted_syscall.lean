import FirecrackerCodeCert.Spec.SeccompRateLimiter

/-!
Negative control 05: `evalCompiledSeccomp` must NOT allow wrong `AUDIT_ARCH` or unlisted `ptrace(101)`.
-/

open FirecrackerCodeCert.Spec

theorem neg_05_seccomp_unlisted_syscall_must_fail :
    evalCompiledSeccomp AUDIT_ARCH_X86_64 firecrackerCoreAllowlist ⟨AUDIT_ARCH_X86_64, 101⟩ =
      SECCOMP_RET_ALLOW := by
  decide
