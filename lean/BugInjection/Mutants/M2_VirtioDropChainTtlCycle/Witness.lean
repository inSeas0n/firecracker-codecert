import Vendor.ConstellationCoreSingle
import FirecrackerCodeCert.Spec.VirtioChain

/-!
# BugInjection Mutant M2 — Witness (`virtio-queue` Dropped TTL Decrement / Cycle DoS)

Targets `third_party/vm-virtio/virtio-queue/src/chain.rs::DescriptorChain::next`:
replacing `self.ttl -= 1;` with `self.ttl = self.queue_size;` allows a circular
descriptor chain (`0 -> 1 -> 0`) to loop past `queue_size` steps without terminating.
-/

namespace BugInjection.Mutants.M2_VirtioDropChainTtlCycle

open FirecrackerCodeCert.Spec

structure M2Input where
  table : List SplitDesc
  queueSize : Nat
  headIdx : Nat
  deriving DecidableEq, Repr

/-- Clean TTL-bounded safety predicate: `walkDescChain` always stops in `<= queueSize` steps. -/
def m2CleanSafe (inp : M2Input) : Bool :=
  decide ((walkDescChain inp.table inp.queueSize inp.headIdx).stepsTaken ≤ inp.queueSize)

/-- Buggy walker with `probeFuel = queueSize + 4` modeling dropped `ttl -= 1`
    (mirrors `patches/m02_virtio_drop_chain_ttl_cycle.diff`). -/
def m2BuggyWalkAux (table : List SplitDesc) (queueSize : Nat) :
    Nat → Nat → Nat → Nat
  | 0, _, steps => steps
  | probe + 1, curIdx, steps =>
    if decide (curIdx < queueSize) then
      match lookupDesc table curIdx with
      | none => steps
      | some d =>
        if d.hasNext then
          m2BuggyWalkAux table queueSize probe d.nextIdx (steps + 1)
        else steps + 1
    else steps

/-- Buggy safety predicate: checks whether mutated walker stays `<= queueSize` steps. -/
def m2BuggySafe (inp : M2Input) : Bool :=
  decide (m2BuggyWalkAux inp.table inp.queueSize (inp.queueSize + 4) inp.headIdx 0 ≤ inp.queueSize)

/-- Concrete 2-cycle counterexample (`0 -> 1 -> 0` in `queueSize = 4`):
    clean walker stops at `4 <= 4`, mutated walker runs `8 > 4` steps. -/
def witnessM2 : M2Input :=
  { table := [⟨4096, 64, true, 1⟩, ⟨8192, 64, true, 0⟩]
    queueSize := 4
    headIdx := 0 }

end BugInjection.Mutants.M2_VirtioDropChainTtlCycle
