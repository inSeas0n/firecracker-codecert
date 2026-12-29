import Vendor.ConstellationCoreSingle
import FirecrackerCodeCert.Spec.Types

/-!
# Tier-2 Executable Model for Pillar 2: `rust-vmm/virtio-queue` Split-Ring Descriptor Chain

Mirrors `virtio-queue 0.18.0` (`src/chain.rs::DescriptorChain::next`):
- `ttl` initialized to `queue_size`, decremented on each `VRING_DESC_F_NEXT` hop,
  set to `0` on terminal descriptor (`!has_next`).
- Rejects `head_index >= queue_size`, OOB `next_index >= queue_size`, circular chains
  (exhausting `ttl == 0` while `has_next`), and chains whose cumulative byte length
  exceeds `u32::MAX` (`VirtIO 1.2 §2.7.5.2`).
-/

namespace FirecrackerCodeCert.Spec

open ConstellationCore.Protocol
open ConstellationCore.BugCert

/-- Simplified VirtIO split descriptor entry (`addr`, `len`, `hasNext`, `nextIdx`). -/
structure SplitDesc where
  bufAddr : Nat
  bufLen : Nat
  hasNext : Bool
  nextIdx : Nat
  deriving DecidableEq, Repr

/-- Total lookup into a descriptor table by index (returns `none` if OOB). -/
def lookupDesc : List SplitDesc → Nat → Option SplitDesc
  | [], _ => none
  | d :: _, 0 => some d
  | _ :: ds, n + 1 => lookupDesc ds n

/-- Outcome of walking a split-ring descriptor chain with explicit TTL budget. -/
structure ChainWalkResult where
  stepsTaken : Nat
  totalBytes : Nat
  terminatedAcyclic : Bool
  deriving DecidableEq, Repr

/-- Structural-recursion TTL-bounded descriptor chain walk matching `DescriptorChain::next`.
    Stops with `terminatedAcyclic = true` iff it encounters a terminal descriptor (`hasNext = false`)
    within `ttl` hops, all visited indices are `< queueSize`, and cumulative `totalBytes < 2^32`. -/
def walkDescChainAux
    (table : List SplitDesc) (queueSize : Nat) :
    Nat → Nat → Nat → Nat → ChainWalkResult
  | 0, _, steps, bytes =>
    ⟨steps, bytes, false⟩
  | ttl + 1, curIdx, steps, bytes =>
    match decide (curIdx < queueSize) with
    | false => ⟨steps, bytes, false⟩
    | true =>
      match lookupDesc table curIdx with
      | none => ⟨steps, bytes, false⟩
      | some d =>
        match decide (bytes + d.bufLen < U32_MOD) with
        | false => ⟨steps, bytes, false⟩
        | true =>
          match d.hasNext with
          | true =>
            walkDescChainAux table queueSize ttl d.nextIdx (steps + 1) (bytes + d.bufLen)
          | false =>
            ⟨steps + 1, bytes + d.bufLen, true⟩

/-- Top-level split-ring chain walker initialized with `ttl = queueSize`. -/
def walkDescChain (table : List SplitDesc) (queueSize headIdx : Nat) : ChainWalkResult :=
  walkDescChainAux table queueSize queueSize headIdx 0 0

/-- Request for Pillar 2 descriptor chain validation. -/
structure DescChainReq where
  queueSize : Nat
  headIdx : Nat
  stepsTaken : Nat
  totalBytes : Nat
  terminatedAcyclic : Bool
  deriving DecidableEq, Repr

/-- Clean Tier-2 evaluator for Pillar 2 (`VirtioDescChainAcyclicBounded`). -/
def evalDescChain (req : DescChainReq) : Option DescChainOut :=
  match decide (0 < req.queueSize) with
  | false => none
  | true =>
    match decide (req.queueSize ≤ VIRTIO_MAX_QUEUE_SIZE) with
    | false => none
    | true =>
      match decide (req.headIdx < req.queueSize) with
      | false => none
      | true =>
        match decide (req.stepsTaken ≤ req.queueSize) with
        | false => none
        | true =>
          match decide (req.totalBytes < U32_MOD) with
          | false => none
          | true =>
            match req.terminatedAcyclic with
            | false => none
            | true =>
              some {
                queueSize := req.queueSize
                headIdx := req.headIdx
                stepsTaken := req.stepsTaken
                totalBytes := req.totalBytes
                terminatedAcyclic := true
              }

/-- Execute `walkDescChain` on a concrete descriptor table and validate through `evalDescChain`. -/
def evalTableChain (table : List SplitDesc) (queueSize headIdx : Nat) : Option DescChainOut :=
  let res := walkDescChain table queueSize headIdx
  evalDescChain ⟨queueSize, headIdx, res.stepsTaken, res.totalBytes, res.terminatedAcyclic⟩

/-- Boolean acceptance wrapper for `evalTableChain`. -/
def evalTableChainOk (table : List SplitDesc) (queueSize headIdx : Nat) : Bool :=
  match evalTableChain table queueSize headIdx with
  | some _ => true
  | none => false

/-- Operational core state for multi-chain VirtIO descriptor processing. -/
structure VirtioChainCore where
  queueSize : Nat
  chainsProcessed : Nat
  maxStepsObserved : Nat
  cycleDetected : Bool
  deriving DecidableEq, Repr

/-- Initial VirtIO queue state with valid power-of-2-bounded queue size. -/
def virtioChainInitCore (qSize : Nat) (s : VirtioChainCore) : Prop :=
  0 < qSize ∧ qSize ≤ VIRTIO_MAX_QUEUE_SIZE ∧
  s = ⟨qSize, 0, 0, false⟩

/-- Symmetric violation observer: true if any chain exceeded `queueSize` steps or looped. -/
def virtioChainViol (s : VirtioChainCore) : Bool :=
  s.cycleDetected || decide (s.queueSize < s.maxStepsObserved)

/-- Constructive `Nat` maximum helper for `VirtioChainRawStep`. -/
def chainNatMax (a b : Nat) : Nat :=
  match decide (a ≤ b) with
  | true => b
  | false => a

/-- Operational clean transition: pops a descriptor chain only when `evalDescChain` admits it. -/
inductive VirtioChainRawStep : VirtioChainCore → VirtioChainCore → Prop
  | processChain (s : VirtioChainCore) (headIdx steps totalBytes : Nat) (o : DescChainOut)
      (hOk : evalDescChain ⟨s.queueSize, headIdx, steps, totalBytes, true⟩ = some o) :
      VirtioChainRawStep s
        ⟨s.queueSize, s.chainsProcessed + 1,
         chainNatMax s.maxStepsObserved o.stepsTaken,
         s.cycleDetected || decide (s.queueSize < o.stepsTaken)⟩

/-- Observed transition system for VirtIO split-ring chain processing via `obsSys`. -/
def virtioChainObsSys (qSize : Nat) : TransSys (ObsState VirtioChainCore) :=
  obsSys (virtioChainInitCore qSize) VirtioChainRawStep virtioChainViol

end FirecrackerCodeCert.Spec
