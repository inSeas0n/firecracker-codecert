import Vendor.ConstellationCoreSingle
import FirecrackerCodeCert.Proofs.GuestMemoryProofs
import BugInjection.Mutants.M1_VmMemWrappingGpaAdd.Witness

/-!
# BugInjection Mutant M1 — Non-Vacuity & Universal Clean Safety (`vm-memory` Wrapping Add)
-/

namespace BugInjection.Mutants.M1_VmMemWrappingGpaAdd

open ConstellationCore.BugCert
open FirecrackerCodeCert.Spec
open FirecrackerCodeCert.Proofs.GuestMemory

/-- Universal clean safety: `evalGuestRange` guarantees wrap-free containment on every request. -/
theorem clean_safe_all (req : GuestRangeReq) : m1CleanSafe req = true := by
  unfold m1CleanSafe
  cases ho : evalGuestRange req with
  | none => rfl
  | some o =>
    have hs := (evalGuestRange_safe req).1 o ho
    exact decide_eq_true ⟨hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1⟩

private theorem witness_clean_safe : m1CleanSafe witnessM1 = true := by decide
private theorem witness_buggy_unsafe : m1BuggySafe witnessM1 = false := by decide

/-- Constructive non-vacuity separation between clean `checked_add` and M1 `wrapping_add`. -/
theorem nonvacuous_separation : m1CleanSafe ≠ m1BuggySafe :=
  clean_ne_buggy_of_bool_witness m1CleanSafe m1BuggySafe witnessM1
    witness_clean_safe witness_buggy_unsafe

end BugInjection.Mutants.M1_VmMemWrappingGpaAdd
