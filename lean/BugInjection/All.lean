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

/-- Dynamically compute a `ClauseResult` from an executable boolean witness separation. -/
def evalSlotClause (code : Nat) (cleanOk buggyOk : Bool) : ClauseResult :=
  match cleanOk && (!buggyOk) with
  | true => .pass
  | false => .fail code

/-- Constructive slot summary list dynamically evaluating all 4 bug-injection witness
    predicates (including independent C11-seccomp and `TokenBucket` sub-clauses for slot 4)
    via `ConstellationCore.BugCert.SlotSummary` & `ClauseResult`. -/
def liveBugSlots : List SlotSummary :=
  [ { slotId := 1
      clauses := [evalSlotClause 1
        (Mutants.M1_VmMemWrappingGpaAdd.m1CleanSafe Mutants.M1_VmMemWrappingGpaAdd.witnessM1)
        (Mutants.M1_VmMemWrappingGpaAdd.m1BuggySafe Mutants.M1_VmMemWrappingGpaAdd.witnessM1)] }
  , { slotId := 2
      clauses := [evalSlotClause 2
        (Mutants.M2_VirtioDropChainTtlCycle.m2CleanSafe Mutants.M2_VirtioDropChainTtlCycle.witnessM2)
        (Mutants.M2_VirtioDropChainTtlCycle.m2BuggySafe Mutants.M2_VirtioDropChainTtlCycle.witnessM2)] }
  , { slotId := 3
      clauses := [evalSlotClause 3
        (Mutants.M3_VirtioAllowNestedIndirect.m3CleanSafe Mutants.M3_VirtioAllowNestedIndirect.witnessM3)
        (Mutants.M3_VirtioAllowNestedIndirect.m3BuggySafe Mutants.M3_VirtioAllowNestedIndirect.witnessM3)] }
  , { slotId := 4
      clauses :=
        [ evalSlotClause 41
            (Mutants.M4_SeccompDefaultAllowAndBucketOverflow.m4SeccompCleanSafe
              Mutants.M4_SeccompDefaultAllowAndBucketOverflow.witnessM4)
            (Mutants.M4_SeccompDefaultAllowAndBucketOverflow.m4SeccompBuggySafe
              Mutants.M4_SeccompDefaultAllowAndBucketOverflow.witnessM4)
        , evalSlotClause 42
            (Mutants.M4_SeccompDefaultAllowAndBucketOverflow.m4BucketCleanSafe
              Mutants.M4_SeccompDefaultAllowAndBucketOverflow.witnessM4)
            (Mutants.M4_SeccompDefaultAllowAndBucketOverflow.m4BucketBuggySafe
              Mutants.M4_SeccompDefaultAllowAndBucketOverflow.witnessM4) ] } ]

/-- All 4 dynamically evaluated bug-injection witness slots pass via `ConstellationCore.BugCert.allSlotsPass`. -/
theorem liveBugSlots_all_pass : allSlotsPass liveBugSlots = true := by
  decide

end BugInjection
