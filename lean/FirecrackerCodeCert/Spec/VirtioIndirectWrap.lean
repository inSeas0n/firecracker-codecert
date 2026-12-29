import Vendor.ConstellationCoreSingle
import FirecrackerCodeCert.Spec.Types

/-!
# Tier-2 Executable Model for Pillar 3: VirtIO 1.2 Indirect Table Non-Nesting & `u16` Wrap Safety

Mirrors `virtio-queue 0.18.0`:
- `src/chain.rs::DescriptorChain::switch_to_indirect_table`: rejects nested
  `VRING_DESC_F_INDIRECT`, enforces 16-byte alignment (`desc.len() & 15 == 0`),
  non-empty table (`table_len > 0` to yield descriptors), and `table_len <= u16::MAX`.
- `src/queue.rs::AvailIter::new`: `(idx - queue.next_avail).0 <= queue.size`
  under `Wrapping<u16>` arithmetic across the `65535 -> 0` wrap boundary.
- `src/queue.rs::Queue::try_set_size`: `0 < size <= MAX_QUEUE_SIZE` and power-of-two.

Natively consumes `ConstellationCore.MemLayout.{blockDivisible, isPow2Nat}`.
-/

namespace FirecrackerCodeCert.Spec

open ConstellationCore.MemLayout

/-- Exact 16-bit wrapping subtraction matching Rust `Wrapping(avail) - Wrapping(nextAvail)`. -/
def wrappingSubU16 (avail nextAvail : Nat) : Nat :=
  (avail % U16_MOD + U16_MOD - nextAvail % U16_MOD) % U16_MOD

/-- Queue-size validity predicate matching `Queue::new` / `Queue::try_set_size`,
    natively using `ConstellationCore.MemLayout.isPow2Nat`. -/
def validQueueSize (qSize maxSize : Nat) : Bool :=
  decide (0 < qSize) &&
  decide (qSize ≤ maxSize) &&
  decide (maxSize ≤ VIRTIO_MAX_QUEUE_SIZE) &&
  isPow2Nat qSize

/-- Indirect descriptor table check matching `switch_to_indirect_table` + non-empty yield,
    natively using `ConstellationCore.MemLayout.blockDivisible`. -/
def checkIndirectTable (alreadyIndirect nestedIndirect : Bool) (indirectLen : Nat) : Bool :=
  (!alreadyIndirect) &&
  (!nestedIndirect) &&
  decide (0 < indirectLen) &&
  blockDivisible indirectLen VIRTIO_DESC_ALIGN &&
  decide (indirectLen / VIRTIO_DESC_ALIGN ≤ U16_MAX)

/-- Request for Pillar 3 indirect-table + `u16` avail-ring wrap check. -/
structure IndirectWrapReq where
  queueSize : Nat
  availIdx : Nat
  nextAvail : Nat
  isIndirect : Bool
  indirectLen : Nat
  nestedIndirect : Bool
  deriving DecidableEq, Repr

/-- Clean Tier-2 evaluator for Pillar 3 (`VirtioIndirectNonNestedAndWrapSafe`). -/
def evalIndirectWrap (req : IndirectWrapReq) : Option IndirectWrapOut :=
  match decide (0 < req.queueSize) with
  | false => none
  | true =>
    match decide (req.queueSize ≤ VIRTIO_MAX_QUEUE_SIZE) with
    | false => none
    | true =>
      match decide (wrappingSubU16 req.availIdx req.nextAvail ≤ req.queueSize) with
      | false => none
      | true =>
        match req.isIndirect with
        | false =>
          some {
            queueSize := req.queueSize
            pendingCount := wrappingSubU16 req.availIdx req.nextAvail
            isIndirect := false
            indirectLen := req.indirectLen
            tableEntries := req.indirectLen / VIRTIO_DESC_ALIGN
            nestedIndirect := req.nestedIndirect
          }
        | true =>
          match decide (0 < req.indirectLen) with
          | false => none
          | true =>
            match blockDivisible req.indirectLen VIRTIO_DESC_ALIGN with
            | false => none
            | true =>
              match decide (req.indirectLen / VIRTIO_DESC_ALIGN ≤ U16_MAX) with
              | false => none
              | true =>
                match req.nestedIndirect with
                | true => none
                | false =>
                  some {
                    queueSize := req.queueSize
                    pendingCount := wrappingSubU16 req.availIdx req.nextAvail
                    isIndirect := true
                    indirectLen := req.indirectLen
                    tableEntries := req.indirectLen / VIRTIO_DESC_ALIGN
                    nestedIndirect := false
                  }

/-- Boolean acceptance wrapper for `evalIndirectWrap`. -/
def evalIndirectWrapOk (req : IndirectWrapReq) : Bool :=
  match evalIndirectWrap req with
  | some _ => true
  | none => false

end FirecrackerCodeCert.Spec
