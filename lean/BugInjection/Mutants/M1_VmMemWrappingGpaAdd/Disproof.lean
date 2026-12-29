import Vendor.ConstellationCoreSingle
import BugInjection.Mutants.M1_VmMemWrappingGpaAdd.Witness

/-!
# BugInjection Mutant M1 — Formal Disproof (`vm-memory` Wrapping Add, `0 sorry`)
-/

namespace BugInjection.Mutants.M1_VmMemWrappingGpaAdd

open ConstellationCore.BugCert
open FirecrackerCodeCert.Spec

private theorem m1_witness_fails : m1BuggySafe witnessM1 = false := by decide

/-- Formal disproof: replacing `checked_add` with `wrapping_add` violates `u64` containment. -/
theorem buggy_not_safe : ¬ (∀ req : GuestRangeReq, m1BuggySafe req = true) :=
  disproof_forall_bool m1BuggySafe witnessM1 m1_witness_fails

end BugInjection.Mutants.M1_VmMemWrappingGpaAdd
