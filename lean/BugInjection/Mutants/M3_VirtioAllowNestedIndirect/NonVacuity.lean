import Vendor.ConstellationCoreSingle
import FirecrackerCodeCert.Proofs.VirtioIndirectWrapProofs
import BugInjection.Mutants.M3_VirtioAllowNestedIndirect.Witness

/-!
# BugInjection Mutant M3 — Non-Vacuity & Universal Clean Safety (VirtIO Nested Indirect)
-/

namespace BugInjection.Mutants.M3_VirtioAllowNestedIndirect

open ConstellationCore.BugCert
open FirecrackerCodeCert.Spec
open FirecrackerCodeCert.Proofs.VirtioIndirectWrap

/-- Universal clean safety: `evalIndirectWrap` never admits a nested indirect descriptor. -/
theorem clean_safe_all (req : IndirectWrapReq) : m3CleanSafe req = true := by
  unfold m3CleanSafe
  cases ho : evalIndirectWrap req with
  | none => rfl
  | some o =>
    dsimp only
    have hs := (evalIndirectWrap_safe req).1 o ho
    cases his : o.isIndirect with
    | false => rfl
    | true =>
      have hnest := (hs.2.2.2.2.2.2.2.2 his).2.2.2.2
      rw [hnest]
      rfl

private theorem witness_clean_safe : m3CleanSafe witnessM3 = true := by decide
private theorem witness_buggy_unsafe : m3BuggySafe witnessM3 = false := by decide

/-- Constructive non-vacuity separation between clean non-nesting check and M3 mutant. -/
theorem nonvacuous_separation : m3CleanSafe ≠ m3BuggySafe :=
  clean_ne_buggy_of_bool_witness m3CleanSafe m3BuggySafe witnessM3
    witness_clean_safe witness_buggy_unsafe

end BugInjection.Mutants.M3_VirtioAllowNestedIndirect
