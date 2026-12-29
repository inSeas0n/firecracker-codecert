import Vendor.ConstellationCoreSingle
import FirecrackerCodeCert.Spec.Types
import FirecrackerCodeCert.Spec.SecuritySpec
import FirecrackerCodeCert.Spec.VirtioChain

/-!
# Pillar 2 Proofs: `virtio-queue` Acyclic TTL-Bounded Split-Ring Descriptor Chains

Zero `def`/`structure`/`inductive` declarations (100% Palomar Kernel #6 clean).
Strictly `<= {propext}` (`0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`).
-/

namespace FirecrackerCodeCert.Proofs.VirtioChain

open ConstellationCore.Protocol
open ConstellationCore.BugCert
open FirecrackerCodeCert.Spec

/-- Structural TTL invariant: `walkDescChainAux` never exceeds `steps + ttl` total hops. -/
theorem walkDescChainAux_steps_le
    (table : List SplitDesc) (queueSize : Nat) :
    ∀ (ttl curIdx steps bytes : Nat),
      (walkDescChainAux table queueSize ttl curIdx steps bytes).stepsTaken ≤ steps + ttl
  | 0, _, steps, _ => Nat.le_refl steps
  | ttl + 1, curIdx, steps, bytes => by
    unfold walkDescChainAux
    cases hidx : decide (curIdx < queueSize) with
    | false =>
      exact Nat.le_add_right steps (ttl + 1)
    | true =>
      dsimp only
      cases hlook : lookupDesc table curIdx with
      | none =>
        exact Nat.le_add_right steps (ttl + 1)
      | some d =>
        dsimp only
        cases hbytes : decide (bytes + d.bufLen < U32_MOD) with
        | false =>
          exact Nat.le_add_right steps (ttl + 1)
        | true =>
          dsimp only
          cases d.hasNext with
          | false =>
            exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le ttl)) steps
          | true =>
            have ih := walkDescChainAux_steps_le table queueSize ttl d.nextIdx (steps + 1) (bytes + d.bufLen)
            rw [Nat.add_right_comm steps 1 ttl, Nat.add_assoc] at ih
            exact ih

/-- Every split-ring descriptor walk terminates in `<= queueSize` steps regardless of cycles. -/
theorem walkDescChain_steps_le_queueSize
    (table : List SplitDesc) (queueSize headIdx : Nat) :
    (walkDescChain table queueSize headIdx).stepsTaken ≤ queueSize := by
  have h := walkDescChainAux_steps_le table queueSize queueSize headIdx 0 0
  rw [Nat.zero_add] at h
  exact h

/-- Structural byte-length invariant: whenever `bytes < 2^32`, `walkDescChainAux` preserves `< 2^32`. -/
theorem walkDescChainAux_bytes_lt_u32
    (table : List SplitDesc) (queueSize : Nat) :
    ∀ (ttl curIdx steps bytes : Nat),
      bytes < U32_MOD →
      (walkDescChainAux table queueSize ttl curIdx steps bytes).totalBytes < U32_MOD
  | 0, _, _, _, hlt => hlt
  | ttl + 1, curIdx, steps, bytes, hlt => by
    unfold walkDescChainAux
    cases hidx : decide (curIdx < queueSize) with
    | false => exact hlt
    | true =>
      dsimp only
      cases hlook : lookupDesc table curIdx with
      | none => exact hlt
      | some d =>
        dsimp only
        cases hbytes : decide (bytes + d.bufLen < U32_MOD) with
        | false => exact hlt
        | true =>
          dsimp only
          have hlt' : bytes + d.bufLen < U32_MOD := of_decide_eq_true hbytes
          cases d.hasNext with
          | false => exact hlt'
          | true =>
            exact walkDescChainAux_bytes_lt_u32 table queueSize ttl d.nextIdx (steps + 1) (bytes + d.bufLen) hlt'

/-- Top-level cumulative byte length of any walk stays strictly `< 2^32` (VirtIO 1.2 §2.7.5.2). -/
theorem walkDescChain_bytes_lt_u32
    (table : List SplitDesc) (queueSize headIdx : Nat) :
    (walkDescChain table queueSize headIdx).totalBytes < U32_MOD :=
  walkDescChainAux_bytes_lt_u32 table queueSize queueSize headIdx 0 0 (by decide)

/-- OOB head index (`queueSize <= headIdx`) always fails closed with `terminatedAcyclic = false`. -/
theorem walkDescChain_oob_head_fails
    (table : List SplitDesc) (queueSize headIdx : Nat) (hoob : queueSize ≤ headIdx) :
    (walkDescChain table queueSize headIdx).terminatedAcyclic = false := by
  unfold walkDescChain
  cases queueSize with
  | zero => rfl
  | succ q =>
    unfold walkDescChainAux
    have hf : decide (headIdx < q + 1) = false := decide_eq_false (Nat.not_lt_of_ge hoob)
    rw [hf]

/-- Self-loop descriptor (`desc[0].hasNext = true`, `desc[0].nextIdx = 0`) exhausts TTL and fails closed. -/
theorem walkDescChainAux_self_loop_false
    (d : SplitDesc) (rest : List SplitDesc) (queueSize : Nat)
    (hnext : d.hasNext = true) (hloop : d.nextIdx = 0) :
    ∀ (ttl steps bytes : Nat),
      (walkDescChainAux (d :: rest) queueSize ttl 0 steps bytes).terminatedAcyclic = false
  | 0, _, _ => rfl
  | ttl + 1, steps, bytes => by
    unfold walkDescChainAux
    cases h0 : decide (0 < queueSize) with
    | false => rfl
    | true =>
      show (match lookupDesc (d :: rest) 0 with
        | none => (⟨steps, bytes, false⟩ : ChainWalkResult)
        | some d0 =>
          match decide (bytes + d0.bufLen < U32_MOD) with
          | false => ⟨steps, bytes, false⟩
          | true =>
            match d0.hasNext with
            | true => walkDescChainAux (d :: rest) queueSize ttl d0.nextIdx (steps + 1) (bytes + d0.bufLen)
            | false => ⟨steps + 1, bytes + d0.bufLen, true⟩).terminatedAcyclic = false
      simp only [lookupDesc]
      cases hb : decide (bytes + d.bufLen < U32_MOD) with
      | false => rfl
      | true =>
        rw [hnext, hloop]
        exact walkDescChainAux_self_loop_false d rest queueSize hnext hloop ttl (steps + 1) (bytes + d.bufLen)

/-- **P2 Headline Theorem**: `evalDescChain` universally satisfies Tier-1
    `VirtioDescChainAcyclicBounded` (soundness, liveness, and cycle/OOB rejection). -/
theorem evalDescChain_safe (req : DescChainReq) :
    VirtioDescChainAcyclicBounded req.queueSize req.headIdx req.stepsTaken
      req.totalBytes req.terminatedAcyclic (evalDescChain req) := by
  refine ⟨?_, ?_, ?_⟩
  · intro o ho
    unfold evalDescChain at ho
    cases h1 : decide (0 < req.queueSize) with
    | false => rw [h1] at ho; cases ho
    | true =>
      rw [h1] at ho
      cases h2 : decide (req.queueSize ≤ VIRTIO_MAX_QUEUE_SIZE) with
      | false => rw [h2] at ho; cases ho
      | true =>
        rw [h2] at ho
        cases h3 : decide (req.headIdx < req.queueSize) with
        | false => rw [h3] at ho; cases ho
        | true =>
          rw [h3] at ho
          cases h4 : decide (req.stepsTaken ≤ req.queueSize) with
          | false => rw [h4] at ho; cases ho
          | true =>
            rw [h4] at ho
            cases h5 : decide (req.totalBytes < U32_MOD) with
            | false => rw [h5] at ho; cases ho
            | true =>
              rw [h5] at ho
              cases h6 : req.terminatedAcyclic with
              | false => rw [h6] at ho; cases ho
              | true =>
                rw [h6] at ho
                cases ho
                exact ⟨rfl, rfl, rfl, rfl,
                       of_decide_eq_true h1, of_decide_eq_true h2,
                       of_decide_eq_true h3, of_decide_eq_true h4,
                       of_decide_eq_true h5, rfl⟩
  · intro ⟨h1, h2, h3, h4, h5, h6⟩
    unfold evalDescChain
    rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3,
        decide_eq_true h4, decide_eq_true h5, h6]
    exact ⟨_, rfl⟩
  · intro hbad
    unfold evalDescChain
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
            | inl hoob =>
              rw [decide_eq_false (Nat.not_lt_of_ge hoob)]
            | inr hrest3 =>
              cases h3 : decide (req.headIdx < req.queueSize) with
              | false => rfl
              | true =>
                cases hrest3 with
                | inl hst =>
                  rw [decide_eq_false (Nat.not_le_of_gt hst)]
                | inr hrest4 =>
                  cases h4 : decide (req.stepsTaken ≤ req.queueSize) with
                  | false => rfl
                  | true =>
                    cases hrest4 with
                    | inl hby =>
                      rw [decide_eq_false (Nat.not_lt_of_ge hby)]
                    | inr hcyc =>
                      cases h5 : decide (req.totalBytes < U32_MOD) with
                      | false => rfl
                      | true =>
                        rw [hcyc]

/-- Every concrete table evaluated through `evalTableChain` satisfies `VirtioDescChainAcyclicBounded`. -/
theorem evalTableChain_safe (table : List SplitDesc) (queueSize headIdx : Nat) :
    VirtioDescChainAcyclicBounded queueSize headIdx
      (walkDescChain table queueSize headIdx).stepsTaken
      (walkDescChain table queueSize headIdx).totalBytes
      (walkDescChain table queueSize headIdx).terminatedAcyclic
      (evalTableChain table queueSize headIdx) :=
  evalDescChain_safe
    ⟨queueSize, headIdx,
     (walkDescChain table queueSize headIdx).stepsTaken,
     (walkDescChain table queueSize headIdx).totalBytes,
     (walkDescChain table queueSize headIdx).terminatedAcyclic⟩

/-- Every reachable state of `virtioChainObsSys` preserves `noViolation` (`ConstellationCore.Protocol`). -/
theorem virtioChainObsSys_all_reachable_safe (qSize : Nat) :
    ∀ st, Reachable (virtioChainObsSys qSize) st → noViolation st := by
  have hInv : InvPreserved (virtioChainObsSys qSize)
      (fun st => st.violated = false ∧ st.core.cycleDetected = false ∧
                 st.core.maxStepsObserved ≤ st.core.queueSize) := by
    refine ⟨?_, ?_⟩
    · intro st hinit
      rcases st with ⟨core, viol⟩
      rcases hinit with ⟨⟨_, _, hEq⟩, hViol⟩
      subst hEq
      have h0 : decide (qSize < 0) = false := decide_eq_false (Nat.not_lt_zero qSize)
      have hv : virtioChainViol ⟨qSize, 0, 0, false⟩ = false := by
        unfold virtioChainViol; rw [h0]; rfl
      rw [hv] at hViol
      exact ⟨hViol, rfl, Nat.zero_le qSize⟩
    · intro st st' ⟨hviol, hcyc, hmax⟩ hstep
      rcases st' with ⟨core', viol'⟩
      rcases hstep with ⟨hraw, hv'⟩
      cases hraw with
      | processChain headIdx steps totalBytes o hOk =>
        have hstLe : o.stepsTaken ≤ st.core.queueSize := by
          unfold evalDescChain at hOk
          cases h1 : decide (0 < st.core.queueSize) with
          | false => rw [h1] at hOk; cases hOk
          | true =>
            rw [h1] at hOk
            cases h2 : decide (st.core.queueSize ≤ VIRTIO_MAX_QUEUE_SIZE) with
            | false => rw [h2] at hOk; cases hOk
            | true =>
              rw [h2] at hOk
              cases h3 : decide (headIdx < st.core.queueSize) with
              | false => rw [h3] at hOk; cases hOk
              | true =>
                rw [h3] at hOk
                cases h4 : decide (steps ≤ st.core.queueSize) with
                | false => rw [h4] at hOk; cases hOk
                | true =>
                  rw [h4] at hOk
                  cases h5 : decide (totalBytes < U32_MOD) with
                  | false => rw [h5] at hOk; cases hOk
                  | true =>
                    rw [h5] at hOk
                    cases hOk
                    exact of_decide_eq_true h4
        have hnotGt : decide (st.core.queueSize < o.stepsTaken) = false :=
          decide_eq_false (Nat.not_lt_of_ge hstLe)
        have hmax' : chainNatMax st.core.maxStepsObserved o.stepsTaken ≤ st.core.queueSize := by
          unfold chainNatMax
          cases decide (st.core.maxStepsObserved ≤ o.stepsTaken) with
          | true => exact hstLe
          | false => exact hmax
        have hnotGtMax : decide (st.core.queueSize < chainNatMax st.core.maxStepsObserved o.stepsTaken) = false :=
          decide_eq_false (Nat.not_lt_of_ge hmax')
        have hcyc' : (st.core.cycleDetected || decide (st.core.queueSize < o.stepsTaken)) = false := by
          rw [hcyc, hnotGt]; rfl
        dsimp only at hv'
        unfold virtioChainViol at hv'
        dsimp only at hv'
        rw [hviol, hcyc', hnotGtMax] at hv'
        exact ⟨hv', hcyc', hmax'⟩
  intro st hreach
  exact (inv_holds_all_reachable (virtioChainObsSys qSize) _ hInv st hreach).1

/-- Monotonic processed-chain counter across `virtioChainObsSys`. -/
theorem virtioChainObsSys_chainsProcessed_mono (qSize : Nat) :
    EpochMono (virtioChainObsSys qSize) (fun st => st.core.chainsProcessed) := by
  intro st st' hstep
  rcases st' with ⟨core', viol'⟩
  rcases hstep with ⟨hraw, _⟩
  cases hraw with
  | processChain _ _ _ _ _ =>
    exact Nat.le_succ st.core.chainsProcessed

end FirecrackerCodeCert.Proofs.VirtioChain
