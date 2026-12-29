import Vendor.ConstellationCoreSingle
import FirecrackerCodeCert.Proofs.SeccompRateLimiterProofs
import BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow.Witness

/-!
# BugInjection Mutant M4 — Non-Vacuity & Universal Clean Safety (Seccomp & `TokenBucket`)
-/

namespace BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow

open ConstellationCore.BugCert
open FirecrackerCodeCert.Spec
open FirecrackerCodeCert.Proofs.SeccompRateLimiter

/-- Universal clean safety: `evalSeccompRate` enforces fail-closed kill AND bucket conservation. -/
theorem clean_safe_all (req : SeccompRateReq) : m4CleanSafe req = true := by
  unfold m4CleanSafe
  cases ho : evalSeccompRate req with
  | none => rfl
  | some o =>
    dsimp only
    have hs := (evalSeccompRate_safe req).1 o ho
    have hbud : decide (o.budgetAfter ≤ o.bucketSize) = true := decide_eq_true hs.2.2.2.2.2.2.2.1
    have hbur : decide (o.burstAfter ≤ o.initialBurst) = true := decide_eq_true hs.2.2.2.2.2.2.2.2
    cases ha : decide (req.arch = req.expectedArch) with
    | false =>
      have hne : req.arch ≠ req.expectedArch := of_decide_eq_false ha
      have hkill : o.actionCode = SECCOMP_RET_KILL_PROCESS := hs.2.1 hne
      rw [hkill, hbud, hbur, Nat.beq_refl]
      rfl
    | true =>
      have heq : req.arch = req.expectedArch := of_decide_eq_true ha
      cases hl : syscallInList req.syscallNr req.allowlist with
      | false =>
        have hkill : o.actionCode = SECCOMP_RET_KILL_PROCESS := hs.2.2.1 ⟨heq, hl⟩
        rw [hkill, hbud, hbur, Nat.beq_refl]
        rfl
      | true =>
        have hallow : o.actionCode = SECCOMP_RET_ALLOW := hs.2.2.2.1 ⟨heq, hl⟩
        rw [hallow, hbud, hbur, Nat.beq_refl]
        rfl

private theorem witness_clean_safe : m4CleanSafe witnessM4 = true := by decide
private theorem witness_buggy_unsafe : m4BuggySafe witnessM4 = false := by decide

/-- Constructive non-vacuity separation between clean P4 enforcement and M4 mutant. -/
theorem nonvacuous_separation : m4CleanSafe ≠ m4BuggySafe :=
  clean_ne_buggy_of_bool_witness m4CleanSafe m4BuggySafe witnessM4
    witness_clean_safe witness_buggy_unsafe

end BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow
