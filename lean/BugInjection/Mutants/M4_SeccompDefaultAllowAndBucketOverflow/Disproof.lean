import Vendor.ConstellationCoreSingle
import BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow.Witness

/-!
# BugInjection Mutant M4 — Formal Disproof (Seccomp Default-Allow & Bucket Overflow, `0 sorry`)
-/

namespace BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow

open ConstellationCore.BugCert
open FirecrackerCodeCert.Spec

private theorem m4_witness_fails : m4BuggySafe witnessM4 = false := by decide

/-- Formal disproof: weakening seccomp fallback to `ALLOW` and dropping `TokenBucket` clamp violates P4. -/
theorem buggy_not_safe : ¬ (∀ req : SeccompRateReq, m4BuggySafe req = true) :=
  disproof_forall_bool m4BuggySafe witnessM4 m4_witness_fails

end BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow
