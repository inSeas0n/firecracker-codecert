import Vendor.ConstellationCoreSingle
import BugInjection.Mutants.M2_VirtioDropChainTtlCycle.Witness

/-!
# BugInjection Mutant M2 — Formal Disproof (`virtio-queue` TTL Cycle, `0 sorry`)
-/

namespace BugInjection.Mutants.M2_VirtioDropChainTtlCycle

open ConstellationCore.BugCert

private theorem m2_witness_fails : m2BuggySafe witnessM2 = false := by decide

/-- Formal disproof: dropping TTL decrement violates `<= queue_size` termination on cycles. -/
theorem buggy_not_safe : ¬ (∀ inp : M2Input, m2BuggySafe inp = true) :=
  disproof_forall_bool m2BuggySafe witnessM2 m2_witness_fails

end BugInjection.Mutants.M2_VirtioDropChainTtlCycle
