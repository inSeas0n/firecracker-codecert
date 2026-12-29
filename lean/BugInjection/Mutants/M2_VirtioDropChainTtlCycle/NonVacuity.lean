import Vendor.ConstellationCoreSingle
import FirecrackerCodeCert.Proofs.VirtioChainProofs
import BugInjection.Mutants.M2_VirtioDropChainTtlCycle.Witness

/-!
# BugInjection Mutant M2 — Non-Vacuity & Universal Clean Safety (`virtio-queue` TTL Cycle)
-/

namespace BugInjection.Mutants.M2_VirtioDropChainTtlCycle

open ConstellationCore.BugCert
open FirecrackerCodeCert.Proofs.VirtioChain

/-- Universal clean safety: TTL-bounded `walkDescChain` never exceeds `queueSize` steps. -/
theorem clean_safe_all (inp : M2Input) : m2CleanSafe inp = true := by
  unfold m2CleanSafe
  exact decide_eq_true (walkDescChain_steps_le_queueSize inp.table inp.queueSize inp.headIdx)

private theorem witness_clean_safe : m2CleanSafe witnessM2 = true := by decide
private theorem witness_buggy_unsafe : m2BuggySafe witnessM2 = false := by decide

/-- Constructive non-vacuity separation between clean TTL walk and M2 cycle mutant. -/
theorem nonvacuous_separation : m2CleanSafe ≠ m2BuggySafe :=
  clean_ne_buggy_of_bool_witness m2CleanSafe m2BuggySafe witnessM2
    witness_clean_safe witness_buggy_unsafe

end BugInjection.Mutants.M2_VirtioDropChainTtlCycle
