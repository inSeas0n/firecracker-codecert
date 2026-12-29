import Vendor.ConstellationCoreSingle
import FirecrackerCodeCert.Spec.Types
import FirecrackerCodeCert.Spec.SecuritySpec
import FirecrackerCodeCert.Spec.VirtioIndirectWrap

/-!
# Pillar 3 Proofs: VirtIO 1.2 Indirect Table Non-Nesting & `u16` Avail-Ring Wrap Safety

Zero `def`/`structure`/`inductive` declarations (100% Palomar Kernel #6 clean).
Strictly `<= {propext}` (`0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`).
-/

namespace FirecrackerCodeCert.Proofs.VirtioIndirectWrap

open ConstellationCore.MemLayout
open FirecrackerCodeCert.Spec

/-- `wrappingSubU16` always lands strictly inside `[0, 65535]`. -/
theorem wrappingSubU16_lt_u16 (avail nextAvail : Nat) :
    wrappingSubU16 avail nextAvail < U16_MOD :=
  Nat.mod_lt _ (by decide)

/-- Zero distance on identical `u16` indices. -/
theorem wrappingSubU16_self (x : Nat) : wrappingSubU16 x x = 0 := by
  unfold wrappingSubU16
  have hle : x % U16_MOD ≤ x % U16_MOD + U16_MOD := Nat.le_add_right _ _
  have hsub : x % U16_MOD + U16_MOD - x % U16_MOD = U16_MOD := by
    rw [Nat.add_comm, Nat.add_sub_cancel]
  rw [hsub]
  rfl

/-- Exact `65535 -> 0` `u16` wraparound witness: `wrappingSubU16 3 65535 = 4`. -/
theorem wrappingSubU16_wrap_boundary :
    wrappingSubU16 0 65535 = 1 ∧ wrappingSubU16 3 65535 = 4 ∧ wrappingSubU16 15 65528 = 23 := by
  decide

/-- Native `ConstellationCore.MemLayout.isPow2Nat_sound` bridge for VirtIO queue size. -/
theorem validQueueSize_sound (qSize maxSize : Nat)
    (h : validQueueSize qSize maxSize = true) :
    0 < qSize ∧ qSize ≤ maxSize ∧ maxSize ≤ VIRTIO_MAX_QUEUE_SIZE ∧ ∃ k, qSize = 2 ^ k := by
  unfold validQueueSize at h
  cases h1 : decide (0 < qSize) with
  | false => rw [h1] at h; cases h
  | true =>
    cases h2 : decide (qSize ≤ maxSize) with
    | false => rw [h1, h2] at h; cases h
    | true =>
      cases h3 : decide (maxSize ≤ VIRTIO_MAX_QUEUE_SIZE) with
      | false => rw [h1, h2, h3] at h; cases h
      | true =>
        cases h4 : isPow2Nat qSize with
        | false => rw [h1, h2, h3, h4] at h; cases h
        | true =>
          have hp := isPow2Nat_sound qSize h4
          exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3, hp.2⟩

/-- Native `ConstellationCore.MemLayout.blockDivisible` bridge for VirtIO 16-byte indirect table. -/
theorem checkIndirectTable_sound (alreadyIndirect nestedIndirect : Bool) (indirectLen : Nat)
    (h : checkIndirectTable alreadyIndirect nestedIndirect indirectLen = true) :
    alreadyIndirect = false ∧
    nestedIndirect = false ∧
    0 < indirectLen ∧
    indirectLen % VIRTIO_DESC_ALIGN = 0 ∧
    (indirectLen / VIRTIO_DESC_ALIGN) * VIRTIO_DESC_ALIGN = indirectLen ∧
    indirectLen / VIRTIO_DESC_ALIGN ≤ U16_MAX := by
  unfold checkIndirectTable at h
  cases h1 : alreadyIndirect with
  | true => rw [h1] at h; cases h
  | false =>
    cases h2 : nestedIndirect with
    | true => rw [h1, h2] at h; cases h
    | false =>
      cases h3 : decide (0 < indirectLen) with
      | false => rw [h1, h2, h3] at h; cases h
      | true =>
        cases h4 : blockDivisible indirectLen VIRTIO_DESC_ALIGN with
        | false => rw [h1, h2, h3, h4] at h; cases h
        | true =>
          cases h5 : decide (indirectLen / VIRTIO_DESC_ALIGN ≤ U16_MAX) with
          | false => rw [h1, h2, h3, h4, h5] at h; cases h
          | true =>
            have hb := blockDivisible_sound indirectLen VIRTIO_DESC_ALIGN h4
            have hr := blockDivisible_reconstruct indirectLen VIRTIO_DESC_ALIGN h4
            exact ⟨rfl, rfl, of_decide_eq_true h3, hb.2, hr, of_decide_eq_true h5⟩

/-- Nested indirect descriptors always fail closed (`VirtIO 1.2 §2.7.5.3.1`). -/
theorem checkIndirectTable_rejects_nested (alreadyIndirect : Bool) (indirectLen : Nat) :
    checkIndirectTable alreadyIndirect true indirectLen = false := by
  unfold checkIndirectTable
  cases alreadyIndirect <;> rfl

/-- Already-indirect context always rejects another indirect switch. -/
theorem checkIndirectTable_rejects_already_indirect (nestedIndirect : Bool) (indirectLen : Nat) :
    checkIndirectTable true nestedIndirect indirectLen = false := by
  rfl

/-- **P3 Headline Theorem**: `evalIndirectWrap` universally satisfies Tier-1
    `VirtioIndirectNonNestedAndWrapSafe` (soundness, liveness, and nesting/wrap rejection). -/
theorem evalIndirectWrap_safe (req : IndirectWrapReq) :
    VirtioIndirectNonNestedAndWrapSafe req.queueSize req.availIdx req.nextAvail
      req.indirectLen req.isIndirect req.nestedIndirect (evalIndirectWrap req) := by
  refine ⟨?_, ?_, ?_⟩
  · intro o ho
    unfold evalIndirectWrap at ho
    cases h1 : decide (0 < req.queueSize) with
    | false => rw [h1] at ho; cases ho
    | true =>
      rw [h1] at ho
      cases h2 : decide (req.queueSize ≤ VIRTIO_MAX_QUEUE_SIZE) with
      | false => rw [h2] at ho; cases ho
      | true =>
        rw [h2] at ho
        cases h3 : decide (wrappingSubU16 req.availIdx req.nextAvail ≤ req.queueSize) with
        | false => rw [h3] at ho; cases ho
        | true =>
          rw [h3] at ho
          cases hind : req.isIndirect with
          | false =>
            rw [hind] at ho
            cases ho
            refine ⟨rfl, rfl, rfl, rfl,
                    of_decide_eq_true h1, of_decide_eq_true h2, rfl, of_decide_eq_true h3, ?_⟩
            intro htf; cases htf
          | true =>
            rw [hind] at ho
            cases h4 : decide (0 < req.indirectLen) with
            | false => rw [h4] at ho; cases ho
            | true =>
              rw [h4] at ho
              cases h5 : blockDivisible req.indirectLen VIRTIO_DESC_ALIGN with
              | false => rw [h5] at ho; cases ho
              | true =>
                rw [h5] at ho
                cases h6 : decide (req.indirectLen / VIRTIO_DESC_ALIGN ≤ U16_MAX) with
                | false => rw [h6] at ho; cases ho
                | true =>
                  rw [h6] at ho
                  cases h7 : req.nestedIndirect with
                  | true => rw [h7] at ho; cases ho
                  | false =>
                    rw [h7] at ho
                    cases ho
                    have hb := blockDivisible_sound req.indirectLen VIRTIO_DESC_ALIGN h5
                    refine ⟨rfl, rfl, rfl, rfl,
                            of_decide_eq_true h1, of_decide_eq_true h2, rfl, of_decide_eq_true h3, ?_⟩
                    intro _
                    exact ⟨of_decide_eq_true h4, hb.2, rfl, of_decide_eq_true h6, rfl⟩
  · intro ⟨h1, h2, h3, hind⟩
    unfold evalIndirectWrap
    have hp : wrappingSubU16 req.availIdx req.nextAvail ≤ req.queueSize := h3
    rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true hp]
    cases his : req.isIndirect with
    | false => exact ⟨_, rfl⟩
    | true =>
      have ⟨hlen, hmod, hcap, hnest⟩ := hind his
      have hbd : blockDivisible req.indirectLen VIRTIO_DESC_ALIGN = true := by
        unfold blockDivisible
        exact decide_eq_true ⟨by decide, hmod⟩
      rw [decide_eq_true hlen, hbd, decide_eq_true hcap, hnest]
      exact ⟨_, rfl⟩
  · intro hbad
    unfold evalIndirectWrap
    cases hbad with
    | inl h0 =>
      have hf : decide (0 < req.queueSize) = false := by rw [h0]; rfl
      rw [hf]
    | inr hrest1 =>
      cases h1 : decide (0 < req.queueSize) with
      | false => rfl
      | true =>
        cases hrest1 with
        | inl hmax =>
          rw [decide_eq_false (Nat.not_le_of_gt hmax)]
        | inr hrest2 =>
          cases h2 : decide (req.queueSize ≤ VIRTIO_MAX_QUEUE_SIZE) with
          | false => rfl
          | true =>
            cases hrest2 with
            | inl hpend =>
              have hpend' : req.queueSize < wrappingSubU16 req.availIdx req.nextAvail := hpend
              rw [decide_eq_false (Nat.not_le_of_gt hpend')]
            | inr hindBad =>
              cases h3 : decide (wrappingSubU16 req.availIdx req.nextAvail ≤ req.queueSize) with
              | false => rfl
              | true =>
                rcases hindBad with ⟨his, hbad2⟩
                rw [his]
                cases hbad2 with
                | inl hz =>
                  have hf : decide (0 < req.indirectLen) = false := by rw [hz]; rfl
                  rw [hf]
                | inr hbad3 =>
                  cases h4 : decide (0 < req.indirectLen) with
                  | false => rfl
                  | true =>
                    cases hbad3 with
                    | inl hne =>
                      have hbd : blockDivisible req.indirectLen VIRTIO_DESC_ALIGN = false := by
                        unfold blockDivisible
                        exact decide_eq_false (fun h => hne h.2)
                      rw [hbd]
                    | inr hbad4 =>
                      cases h5 : blockDivisible req.indirectLen VIRTIO_DESC_ALIGN with
                      | false => rfl
                      | true =>
                        cases hbad4 with
                        | inl hbig =>
                          rw [decide_eq_false (Nat.not_le_of_gt hbig)]
                        | inr hnest =>
                          cases h6 : decide (req.indirectLen / VIRTIO_DESC_ALIGN ≤ U16_MAX) with
                          | false => rfl
                          | true =>
                            rw [hnest]

end FirecrackerCodeCert.Proofs.VirtioIndirectWrap
