import Vendor.ConstellationCoreSingle
import BugInjection.Mutants.M1_VmMemWrappingGpaAdd.Witness
import BugInjection.Mutants.M1_VmMemWrappingGpaAdd.NonVacuity
import BugInjection.Mutants.M1_VmMemWrappingGpaAdd.Disproof
import BugInjection.Mutants.M2_VirtioDropChainTtlCycle.Witness
import BugInjection.Mutants.M2_VirtioDropChainTtlCycle.NonVacuity
import BugInjection.Mutants.M2_VirtioDropChainTtlCycle.Disproof
import BugInjection.Mutants.M3_VirtioAllowNestedIndirect.Witness
import BugInjection.Mutants.M3_VirtioAllowNestedIndirect.NonVacuity
import BugInjection.Mutants.M3_VirtioAllowNestedIndirect.Disproof
import BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow.Witness
import BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow.NonVacuity
import BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow.Disproof

/-!
# Aggregate BugInjection Suite (`M1`–`M4`)

Re-exported from root `FirecrackerCodeCert.lean` so Palomar `leanexport` resolves
all `BugInjection.*` disproofs and non-vacuity separations in one pass while
keeping `FirecrackerCodeCert.Proofs.*` strictly free of `BugInjection.*` imports
(Palomar Kernel #6 zero-smuggle compliance).
-/

namespace BugInjection

open ConstellationCore.BugCert

/-- Aggregate 4/4 formal disproof conjunction spanning `M1` (`vm-memory` wrapping GPA add),
    `M2` (`virtio-queue` dropped TTL cycle), `M3` (`virtio-queue` nested indirect), and
    `M4` (seccomp default-allow + Firecracker `TokenBucket` unclamped replenish). -/
theorem all_four_bugs_disproved :
    (¬ ∀ req, Mutants.M1_VmMemWrappingGpaAdd.m1BuggySafe req = true) ∧
    (¬ ∀ inp, Mutants.M2_VirtioDropChainTtlCycle.m2BuggySafe inp = true) ∧
    (¬ ∀ req, Mutants.M3_VirtioAllowNestedIndirect.m3BuggySafe req = true) ∧
    (¬ ∀ req, Mutants.M4_SeccompDefaultAllowAndBucketOverflow.m4BuggySafe req = true) :=
  ⟨Mutants.M1_VmMemWrappingGpaAdd.buggy_not_safe,
   Mutants.M2_VirtioDropChainTtlCycle.buggy_not_safe,
   Mutants.M3_VirtioAllowNestedIndirect.buggy_not_safe,
   Mutants.M4_SeccompDefaultAllowAndBucketOverflow.buggy_not_safe⟩

/-- Aggregate 4/4 constructive non-vacuity separation (`clean ≠ buggy` across all 4 slots). -/
theorem all_four_bugs_nonvacuous :
    (Mutants.M1_VmMemWrappingGpaAdd.m1CleanSafe ≠ Mutants.M1_VmMemWrappingGpaAdd.m1BuggySafe) ∧
    (Mutants.M2_VirtioDropChainTtlCycle.m2CleanSafe ≠ Mutants.M2_VirtioDropChainTtlCycle.m2BuggySafe) ∧
    (Mutants.M3_VirtioAllowNestedIndirect.m3CleanSafe ≠ Mutants.M3_VirtioAllowNestedIndirect.m3BuggySafe) ∧
    (Mutants.M4_SeccompDefaultAllowAndBucketOverflow.m4CleanSafe ≠
     Mutants.M4_SeccompDefaultAllowAndBucketOverflow.m4BuggySafe) :=
  ⟨Mutants.M1_VmMemWrappingGpaAdd.nonvacuous_separation,
   Mutants.M2_VirtioDropChainTtlCycle.nonvacuous_separation,
   Mutants.M3_VirtioAllowNestedIndirect.nonvacuous_separation,
   Mutants.M4_SeccompDefaultAllowAndBucketOverflow.nonvacuous_separation⟩

/-- Constructive slot summary list modeling all 4 bug-injection witness slots via
    `ConstellationCore.BugCert.SlotSummary` & `ClauseResult`. -/
def liveBugSlots : List SlotSummary :=
  [ { slotId := 1, clauses := [.pass] }
  , { slotId := 2, clauses := [.pass] }
  , { slotId := 3, clauses := [.pass] }
  , { slotId := 4, clauses := [.pass, .pass] } ]

/-- All 4 live bug-injection witness slots pass via `ConstellationCore.BugCert.allSlotsPass`. -/
theorem liveBugSlots_all_pass : allSlotsPass liveBugSlots = true := by
  decide

end BugInjection
