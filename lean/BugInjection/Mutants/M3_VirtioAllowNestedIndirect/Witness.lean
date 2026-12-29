import Vendor.ConstellationCoreSingle
import FirecrackerCodeCert.Spec.VirtioIndirectWrap

/-!
# BugInjection Mutant M3 — Witness (`virtio-queue` Allow Nested Indirect Descriptor)

Targets `third_party/vm-virtio/virtio-queue/src/chain.rs::switch_to_indirect_table`:
dropping `if self.is_indirect { return Err(Error::InvalidIndirectDescriptor); }`
permits nested `VRING_DESC_F_INDIRECT` tables in violation of OASIS VirtIO 1.2 §2.7.5.3.1.
-/

namespace BugInjection.Mutants.M3_VirtioAllowNestedIndirect

open ConstellationCore.MemLayout
open FirecrackerCodeCert.Spec

/-- Clean indirect-descriptor safety check: nested indirect descriptors are always rejected. -/
def m3CleanSafe (req : IndirectWrapReq) : Bool :=
  match evalIndirectWrap req with
  | none => true
  | some o => (!o.isIndirect) || (!o.nestedIndirect)

/-- Buggy indirect evaluator omitting `!nestedIndirect` (mirrors `patches/m03_virtio_allow_nested_indirect.diff`). -/
def m3BuggyEval (req : IndirectWrapReq) : Option IndirectWrapOut :=
  if decide (0 < req.queueSize) && decide (req.queueSize ≤ VIRTIO_MAX_QUEUE_SIZE) then
    let pending := wrappingSubU16 req.availIdx req.nextAvail
    if decide (pending ≤ req.queueSize) then
      if req.isIndirect then
        if decide (0 < req.indirectLen) && blockDivisible req.indirectLen VIRTIO_DESC_ALIGN &&
           decide (req.indirectLen / VIRTIO_DESC_ALIGN ≤ U16_MAX) then
          some ⟨req.queueSize, pending, true, req.indirectLen,
                req.indirectLen / VIRTIO_DESC_ALIGN, req.nestedIndirect⟩
        else none
      else
        some ⟨req.queueSize, pending, false, req.indirectLen,
              req.indirectLen / VIRTIO_DESC_ALIGN, req.nestedIndirect⟩
    else none
  else none

/-- Safety check over M3 buggy evaluator: fails if a nested indirect table is admitted. -/
def m3BuggySafe (req : IndirectWrapReq) : Bool :=
  match m3BuggyEval req with
  | none => true
  | some o => (!o.isIndirect) || (!o.nestedIndirect)

/-- Concrete VirtIO 1.2 §2.7.5.3.1 nested indirect table counterexample. -/
def witnessM3 : IndirectWrapReq :=
  { queueSize := 16
    availIdx := 1
    nextAvail := 0
    isIndirect := true
    indirectLen := 32
    nestedIndirect := true }

end BugInjection.Mutants.M3_VirtioAllowNestedIndirect
