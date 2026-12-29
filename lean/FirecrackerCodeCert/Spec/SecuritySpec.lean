import Vendor.ConstellationCoreSingle
import FirecrackerCodeCert.Spec.Types

/-!
# Tier-1 Normative Security Specifications for `FirecrackerCodeCert` (`rust-vmm` + Firecracker)

Human-auditable normative security predicates (Stratum 1, `<= 5.0%` project-owned
ex-vendor LOC, including transitive import closure `SecuritySpec.lean + Types.lean`).
Zero calls to Tier-2 validators; every `Option`-returning predicate states independent
semantic preconditions with bidirectional soundness, acceptance/liveness, and rejection
clauses so trivial `none` or constant stubs cannot satisfy Tier-1.
-/

namespace FirecrackerCodeCert.Spec

open ConstellationCore.ByteSec

/-- P1: `vm-memory` `GuestAddress` wrap-free addition & contiguous region containment
    (`checked_add`, `GuestRegionMmap::with_arc`, `check_range`), blocking `u64` wraparound
    and guest-to-host heap overruns. -/
def GuestAddrWrapFreeContainment
    (regionBase regionLen addr len : Nat) (out : Option GuestRangeOut) : Prop :=
  (∀ o, out = some o →
    o.regionBase = regionBase ∧
    o.regionLen = regionLen ∧
    o.addr = addr ∧
    o.len = len ∧
    0 < o.regionLen ∧
    o.regionBase + o.regionLen < U64_MOD ∧
    o.addr + o.len < U64_MOD ∧
    o.regionBase ≤ o.addr ∧
    o.addr < o.regionBase + o.regionLen ∧
    o.addr + o.len ≤ o.regionBase + o.regionLen ∧
    o.relOffset = o.addr - o.regionBase ∧
    noOverflowWindow o.relOffset o.len o.regionLen) ∧
  ((0 < regionLen ∧ regionBase + regionLen < U64_MOD ∧ addr + len < U64_MOD ∧
    regionBase ≤ addr ∧ addr < regionBase + regionLen ∧ addr + len ≤ regionBase + regionLen) →
    ∃ o, out = some o) ∧
  ((regionLen = 0 ∨ U64_MOD ≤ regionBase + regionLen ∨ U64_MOD ≤ addr + len ∨
    addr < regionBase ∨ regionBase + regionLen ≤ addr ∨ regionBase + regionLen < addr + len) →
    out = none)

/-- P2: `virtio-queue` split-ring descriptor chain acyclicity and `queue_size` TTL bound
    plus VirtIO 1.2 §2.7.5.2 `totalBytes < 2^32` accumulation bound. -/
def VirtioDescChainAcyclicBounded
    (queueSize headIdx stepsTaken totalBytes : Nat)
    (terminatedAcyclic : Bool) (out : Option DescChainOut) : Prop :=
  (∀ o, out = some o →
    o.queueSize = queueSize ∧
    o.headIdx = headIdx ∧
    o.stepsTaken = stepsTaken ∧
    o.totalBytes = totalBytes ∧
    0 < o.queueSize ∧
    o.queueSize ≤ VIRTIO_MAX_QUEUE_SIZE ∧
    o.headIdx < o.queueSize ∧
    o.stepsTaken ≤ o.queueSize ∧
    o.totalBytes < U32_MOD ∧
    o.terminatedAcyclic = true) ∧
  ((0 < queueSize ∧ queueSize ≤ VIRTIO_MAX_QUEUE_SIZE ∧ headIdx < queueSize ∧
    stepsTaken ≤ queueSize ∧ totalBytes < U32_MOD ∧ terminatedAcyclic = true) →
    ∃ o, out = some o) ∧
  ((queueSize = 0 ∨ VIRTIO_MAX_QUEUE_SIZE < queueSize ∨ queueSize ≤ headIdx ∨
    queueSize < stepsTaken ∨ U32_MOD ≤ totalBytes ∨ terminatedAcyclic = false) →
    out = none)

/-- P3: VirtIO 1.2 §2.7.5.3.1 indirect descriptor table non-empty, 16-byte aligned,
    entry-count bounded, non-nested (`VRING_DESC_F_INDIRECT`), and `u16` wrapping
    available-ring distance `avail.wrapping_sub(next_avail) <= queue_size`. -/
def VirtioIndirectNonNestedAndWrapSafe
    (queueSize availIdx nextAvail indirectLen : Nat)
    (isIndirect nestedIndirect : Bool) (out : Option IndirectWrapOut) : Prop :=
  (∀ o, out = some o →
    o.queueSize = queueSize ∧
    o.isIndirect = isIndirect ∧
    o.indirectLen = indirectLen ∧
    o.nestedIndirect = nestedIndirect ∧
    0 < o.queueSize ∧
    o.queueSize ≤ VIRTIO_MAX_QUEUE_SIZE ∧
    o.pendingCount = (availIdx % U16_MOD + U16_MOD - nextAvail % U16_MOD) % U16_MOD ∧
    o.pendingCount ≤ o.queueSize ∧
    (o.isIndirect = true →
      0 < o.indirectLen ∧
      o.indirectLen % VIRTIO_DESC_ALIGN = 0 ∧
      o.tableEntries = o.indirectLen / VIRTIO_DESC_ALIGN ∧
      o.tableEntries ≤ U16_MAX ∧
      o.nestedIndirect = false)) ∧
  ((0 < queueSize ∧ queueSize ≤ VIRTIO_MAX_QUEUE_SIZE ∧
    (availIdx % U16_MOD + U16_MOD - nextAvail % U16_MOD) % U16_MOD ≤ queueSize ∧
    (isIndirect = true →
      0 < indirectLen ∧ indirectLen % VIRTIO_DESC_ALIGN = 0 ∧
      indirectLen / VIRTIO_DESC_ALIGN ≤ U16_MAX ∧ nestedIndirect = false)) →
    ∃ o, out = some o) ∧
  ((queueSize = 0 ∨ VIRTIO_MAX_QUEUE_SIZE < queueSize ∨
    queueSize < (availIdx % U16_MOD + U16_MOD - nextAvail % U16_MOD) % U16_MOD ∨
    (isIndirect = true ∧
      (indirectLen = 0 ∨ indirectLen % VIRTIO_DESC_ALIGN ≠ 0 ∨
       U16_MAX < indirectLen / VIRTIO_DESC_ALIGN ∨ nestedIndirect = true))) →
    out = none)

/-- P4: Firecracker seccomp-BPF fail-closed kill on wrong `AUDIT_ARCH` or unlisted syscall
    paired with `TokenBucket` capacity/burst conservation (`0 <= budget <= size`,
    `0 <= burst <= initialBurst`). -/
def SeccompBpfDefaultKillAndTokenConservation
    (arch expectedArch syscallNr : Nat) (allowlisted : Bool)
    (bucketSize initialBurst refillTimeMs : Nat)
    (out : Option SeccompRateOut) : Prop :=
  (∀ o, out = some o →
    o.syscallNr = syscallNr ∧
    (arch ≠ expectedArch → o.actionCode = SECCOMP_RET_KILL_PROCESS) ∧
    (arch = expectedArch ∧ allowlisted = false → o.actionCode = SECCOMP_RET_KILL_PROCESS) ∧
    (arch = expectedArch ∧ allowlisted = true → o.actionCode = SECCOMP_RET_ALLOW) ∧
    0 < o.bucketSize ∧
    o.bucketSize = bucketSize ∧
    o.initialBurst = initialBurst ∧
    o.budgetAfter ≤ o.bucketSize ∧
    o.burstAfter ≤ o.initialBurst) ∧
  ((0 < bucketSize ∧ 0 < refillTimeMs) → ∃ o, out = some o) ∧
  ((bucketSize = 0 ∨ refillTimeMs = 0) → out = none)

/-- P5a: Anti-Goodhart Dual-TCB ex-vendor dominance (`tier1 * 20 <= proj -> tier1 * 20 < proj + vendor`). -/
def FirecrackerDualTcbDominance (tier1Loc projOwnedLoc vendorLoc : Nat) : Prop :=
  0 < tier1Loc ∧
  tier1Loc * 20 ≤ projOwnedLoc ∧
  0 < vendorLoc ∧
  tier1Loc * 20 < projOwnedLoc + vendorLoc

/-- P5b: End-to-end 4-pillar + Dual-TCB compositional MicroVM isolation contract. -/
def FirecrackerEndToEndSafe
    (regionBase regionLen addr len : Nat) (o1 : Option GuestRangeOut)
    (queueSize2 headIdx stepsTaken totalBytes : Nat) (terminatedAcyclic : Bool)
    (o2 : Option DescChainOut)
    (queueSize3 availIdx nextAvail indirectLen : Nat) (isIndirect nestedIndirect : Bool)
    (o3 : Option IndirectWrapOut)
    (arch expectedArch syscallNr : Nat) (allowlisted : Bool)
    (bucketSize initialBurst refillTimeMs : Nat)
    (o4 : Option SeccompRateOut)
    (tier1Loc projOwnedLoc vendorLoc : Nat) : Prop :=
  GuestAddrWrapFreeContainment regionBase regionLen addr len o1 ∧
  VirtioDescChainAcyclicBounded queueSize2 headIdx stepsTaken totalBytes terminatedAcyclic o2 ∧
  VirtioIndirectNonNestedAndWrapSafe queueSize3 availIdx nextAvail indirectLen isIndirect nestedIndirect o3 ∧
  SeccompBpfDefaultKillAndTokenConservation arch expectedArch syscallNr allowlisted
    bucketSize initialBurst refillTimeMs o4 ∧
  FirecrackerDualTcbDominance tier1Loc projOwnedLoc vendorLoc

end FirecrackerCodeCert.Spec
