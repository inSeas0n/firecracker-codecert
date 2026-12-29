import Vendor.ConstellationCoreSingle
import BugInjection.Mutants.M3_VirtioAllowNestedIndirect.Witness

/-!
# BugInjection Mutant M3 — Formal Disproof (VirtIO Nested Indirect, `0 sorry`)
-/

namespace BugInjection.Mutants.M3_VirtioAllowNestedIndirect

open ConstellationCore.BugCert
open FirecrackerCodeCert.Spec

private theorem m3_witness_fails : m3BuggySafe witnessM3 = false := by decide

/-- Formal disproof: dropping `is_indirect` nesting guard violates VirtIO 1.2 §2.7.5.3.1. -/
theorem buggy_not_safe : ¬ (∀ req : IndirectWrapReq, m3BuggySafe req = true) :=
  disproof_forall_bool m3BuggySafe witnessM3 m3_witness_fails

end BugInjection.Mutants.M3_VirtioAllowNestedIndirect
