import Vendor.ConstellationCoreSingle
import FirecrackerCodeCert.Spec.Types
import FirecrackerCodeCert.Spec.SecuritySpec
import FirecrackerCodeCert.Spec.GuestMemory

/-!
# Pillar 1 Proofs: `vm-memory` Wrap-Free Guest Physical Address Containment

Zero `def`/`structure`/`inductive` declarations (100% Palomar Kernel #6 clean).
Strictly `<= {propext}` (`0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`).
-/

namespace FirecrackerCodeCert.Proofs.GuestMemory

open ConstellationCore.ByteSec
open ConstellationCore.MemLayout
open ConstellationCore.Protocol
open ConstellationCore.BugCert
open FirecrackerCodeCert.Spec

/-- `checkedAddU64` returns `some s` iff `a + b < 2^64 ∧ s = a + b`. -/
theorem checkedAddU64_eq_some_iff (a b s : Nat) :
    checkedAddU64 a b = some s ↔ a + b < U64_MOD ∧ s = a + b := by
  unfold checkedAddU64
  cases h : decide (a + b < U64_MOD) with
  | true =>
    have hlt : a + b < U64_MOD := of_decide_eq_true h
    constructor
    · intro hs
      cases hs
      exact ⟨hlt, rfl⟩
    · intro ⟨_, heq⟩
      rw [heq]
  | false =>
    have hge : ¬ (a + b < U64_MOD) := of_decide_eq_false h
    constructor
    · intro hs; cases hs
    · intro ⟨hlt, _⟩; exact False.elim (hge hlt)

/-- `checkedAddU64` rejects every `u64` wraparound (`a + b >= 2^64`). -/
theorem checkedAddU64_overflow_none (a b : Nat) (h : U64_MOD ≤ a + b) :
    checkedAddU64 a b = none := by
  unfold checkedAddU64
  have hfalse : decide (a + b < U64_MOD) = false :=
    decide_eq_false (Nat.not_lt_of_ge h)
  rw [hfalse]

/-- `checkedSubU64` returns `some d` iff `b <= a ∧ d = a - b`. -/
theorem checkedSubU64_eq_some_iff (a b d : Nat) :
    checkedSubU64 a b = some d ↔ b ≤ a ∧ d = a - b := by
  unfold checkedSubU64
  cases h : decide (b ≤ a) with
  | true =>
    have hle : b ≤ a := of_decide_eq_true h
    constructor
    · intro hs; cases hs; exact ⟨hle, rfl⟩
    · intro ⟨_, heq⟩; rw [heq]
  | false =>
    have hgt : ¬ (b ≤ a) := of_decide_eq_false h
    constructor
    · intro hs; cases hs
    · intro ⟨hle, _⟩; exact False.elim (hgt hle)

private theorem rel_offset_window_sound (base rlen addr len : Nat)
    (hba : base ≤ addr) (hend : addr + len ≤ base + rlen) :
    noOverflowWindow (addr - base) len rlen := by
  have hsum : (addr - base) + len ≤ rlen := by
    have h1 : base + ((addr - base) + len) = addr + len := by
      rw [← Nat.add_assoc, Nat.add_sub_of_le hba]
    exact Nat.le_of_add_le_add_left (a := base) (by rw [h1]; exact hend)
  exact sliceInBounds_sound (addr - base) len rlen (decide_eq_true hsum)

/-- **P1 Headline Theorem**: `evalGuestRange` universally satisfies Tier-1
    `GuestAddrWrapFreeContainment` (soundness, acceptance liveness, and wrap/OOB rejection). -/
theorem evalGuestRange_safe (req : GuestRangeReq) :
    GuestAddrWrapFreeContainment req.regionBase req.regionLen req.addr req.len
      (evalGuestRange req) := by
  refine ⟨?_, ?_, ?_⟩
  · intro o ho
    unfold evalGuestRange at ho
    cases hpos : decide (0 < req.regionLen) with
    | false => rw [hpos] at ho; cases ho
    | true =>
      rw [hpos] at ho; dsimp only at ho
      have hrpos : 0 < req.regionLen := of_decide_eq_true hpos
      cases hre : checkedAddU64 req.regionBase req.regionLen with
      | none => rw [hre] at ho; cases ho
      | some regionEnd =>
        rw [hre] at ho; dsimp only at ho
        have ⟨hreLt, hreEq⟩ := (checkedAddU64_eq_some_iff _ _ _).mp hre
        cases hae : checkedAddU64 req.addr req.len with
        | none => rw [hae] at ho; cases ho
        | some accessEnd =>
          rw [hae] at ho; dsimp only at ho
          have ⟨haeLt, haeEq⟩ := (checkedAddU64_eq_some_iff _ _ _).mp hae
          cases hge : decide (req.regionBase ≤ req.addr) with
          | false => rw [hge] at ho; cases ho
          | true =>
            rw [hge] at ho; dsimp only at ho
            have hba : req.regionBase ≤ req.addr := of_decide_eq_true hge
            cases halt : decide (req.addr < regionEnd) with
            | false => rw [halt] at ho; cases ho
            | true =>
              rw [halt] at ho; dsimp only at ho
              have hlt0 : req.addr < regionEnd := of_decide_eq_true halt
              rw [hreEq] at hlt0
              cases hle : decide (accessEnd ≤ regionEnd) with
              | false => rw [hle] at ho; cases ho
              | true =>
                rw [hle] at ho; dsimp only at ho
                have hend0 : accessEnd ≤ regionEnd := of_decide_eq_true hle
                rw [haeEq, hreEq] at hend0
                cases ho
                exact ⟨rfl, rfl, rfl, rfl, hrpos, hreLt, haeLt, hba, hlt0, hend0, rfl,
                       rel_offset_window_sound _ _ _ _ hba hend0⟩
  · intro ⟨hrpos, hreLt, haeLt, hba, halt, hend⟩
    unfold evalGuestRange
    have h1 : decide (0 < req.regionLen) = true := decide_eq_true hrpos
    have h2 : checkedAddU64 req.regionBase req.regionLen = some (req.regionBase + req.regionLen) :=
      (checkedAddU64_eq_some_iff _ _ _).mpr ⟨hreLt, rfl⟩
    have h3 : checkedAddU64 req.addr req.len = some (req.addr + req.len) :=
      (checkedAddU64_eq_some_iff _ _ _).mpr ⟨haeLt, rfl⟩
    have h4 : decide (req.regionBase ≤ req.addr) = true := decide_eq_true hba
    have h4b : decide (req.addr < req.regionBase + req.regionLen) = true := decide_eq_true halt
    have h5 : decide (req.addr + req.len ≤ req.regionBase + req.regionLen) = true :=
      decide_eq_true hend
    rw [h1]; dsimp only
    rw [h2]; dsimp only
    rw [h3]; dsimp only
    rw [h4]; dsimp only
    rw [h4b]; dsimp only
    rw [h5]; dsimp only
    exact ⟨_, rfl⟩
  · intro hbad
    unfold evalGuestRange
    cases hbad with
    | inl hzero =>
      have hf : decide (0 < req.regionLen) = false := by
        rw [hzero]; rfl
      rw [hf]
    | inr hrest =>
      cases hpos : decide (0 < req.regionLen) with
      | false => rfl
      | true =>
        dsimp only
        cases hrest with
        | inl hreOv =>
          rw [checkedAddU64_overflow_none _ _ hreOv]
        | inr hrest2 =>
          cases hre : checkedAddU64 req.regionBase req.regionLen with
          | none => rfl
          | some regionEnd =>
            dsimp only
            have ⟨_, hreEq⟩ := (checkedAddU64_eq_some_iff _ _ _).mp hre
            cases hrest2 with
            | inl haeOv =>
              rw [checkedAddU64_overflow_none _ _ haeOv]
            | inr hrest3 =>
              cases hae : checkedAddU64 req.addr req.len with
              | none => rfl
              | some accessEnd =>
                dsimp only
                have ⟨_, haeEq⟩ := (checkedAddU64_eq_some_iff _ _ _).mp hae
                cases hrest3 with
                | inl hlt =>
                  have hf : decide (req.regionBase ≤ req.addr) = false :=
                    decide_eq_false (Nat.not_le_of_gt hlt)
                  rw [hf]
                | inr hrest4 =>
                  cases hge : decide (req.regionBase ≤ req.addr) with
                  | false => rfl
                  | true =>
                    dsimp only
                    cases hrest4 with
                    | inl hage =>
                      have hage' : regionEnd ≤ req.addr := by
                        rw [hreEq]; exact hage
                      have hf : decide (req.addr < regionEnd) = false :=
                        decide_eq_false (Nat.not_lt_of_ge hage')
                      rw [hf]
                    | inr hgt =>
                      cases halt : decide (req.addr < regionEnd) with
                      | false => rfl
                      | true =>
                        dsimp only
                        have hgt' : regionEnd < accessEnd := by
                          rw [hreEq, haeEq]; exact hgt
                        have hf : decide (accessEnd ≤ regionEnd) = false :=
                          decide_eq_false (Nat.not_le_of_gt hgt')
                        rw [hf]

/-- Disjoint non-overlapping sorted regions satisfy `ConstellationCore.MemLayout.spansDisjoint`. -/
theorem checkTwoRegionsDisjoint_sound (b1 l1 b2 l2 : Nat)
    (h : checkTwoRegionsDisjoint b1 l1 b2 l2 = true) :
    0 < l1 ∧ 0 < l2 ∧ b1 + l1 < U64_MOD ∧ b2 + l2 < U64_MOD ∧ spansDisjoint b1 l1 b2 := by
  unfold checkTwoRegionsDisjoint at h
  cases h1 : decide (0 < l1) with
  | false => rw [h1] at h; exact False.elim (Bool.noConfusion h)
  | true =>
    cases h2 : decide (0 < l2) with
    | false => rw [h1, h2] at h; exact False.elim (Bool.noConfusion h)
    | true =>
      cases h3 : decide (b1 + l1 < U64_MOD) with
      | false => rw [h1, h2, h3] at h; exact False.elim (Bool.noConfusion h)
      | true =>
        cases h4 : decide (b2 + l2 < U64_MOD) with
        | false => rw [h1, h2, h3, h4] at h; exact False.elim (Bool.noConfusion h)
        | true =>
          cases h5 : decide (b1 + l1 ≤ b2) with
          | false => rw [h1, h2, h3, h4, h5] at h; exact False.elim (Bool.noConfusion h)
          | true =>
            have hdisj : b1 + l1 ≤ b2 := of_decide_eq_true h5
            exact ⟨of_decide_eq_true h1, of_decide_eq_true h2,
                   of_decide_eq_true h3, of_decide_eq_true h4, hdisj⟩

/-- Native `ConstellationCore.MemLayout.mmapSubrangeSafe` bridge for aligned guest RAM slices. -/
theorem checkAlignedGuestMmap_sound (regionLen baseOff subOff subLen align : Nat)
    (h : checkAlignedGuestMmap regionLen baseOff subOff subLen align = true) :
    (0 < align ∧ ∃ k, align = 2 ^ k) ∧
    baseOff % align = 0 ∧
    subOff % align = 0 ∧
    noOverflowWindow (baseOff + subOff) subLen regionLen :=
  mmapSubrangeSafe_sound baseOff subOff subLen regionLen align h

/-- Every reachable state of `guestMemObsSys` preserves `noViolation` (`ConstellationCore.Protocol`). -/
theorem guestMemObsSys_all_reachable_safe (base len : Nat) :
    ∀ st, Reachable (guestMemObsSys base len) st → noViolation st := by
  have hInv : InvPreserved (guestMemObsSys base len)
      (fun st => st.violated = false ∧ st.core.outOfBounds = false) := by
    refine ⟨?_, ?_⟩
    · intro st hinit
      rcases st with ⟨core, viol⟩
      rcases hinit with ⟨⟨_, hOv, hEq⟩, hViol⟩
      subst hEq
      have h1 : decide (U64_MOD ≤ base) = false :=
        decide_eq_false (Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.le_add_right base len) hOv))
      have h2 : decide (base + len < base) = false :=
        decide_eq_false (Nat.not_lt_of_ge (Nat.le_add_right base len))
      have hVfalse : guestMemViol ⟨base, len, 0, base, false⟩ = false := by
        unfold guestMemViol
        rw [h1, h2]
        rfl
      rw [hVfalse] at hViol
      exact ⟨hViol, rfl⟩
    · intro st st' ⟨hviol, hoob⟩ hstep
      rcases st' with ⟨core', viol'⟩
      rcases hstep with ⟨hraw, hv'⟩
      cases hraw with
      | access addr accLen o hValid =>
        have hspec := (evalGuestRange_safe ⟨st.core.regionBase, st.core.regionLen, addr, accLen⟩).1 o hValid
        have hnoOv : decide (U64_MOD ≤ o.addr + o.len) = false :=
          decide_eq_false (Nat.not_le_of_gt hspec.2.2.2.2.2.2.1)
        have hnoEsc : decide (st.core.regionBase + st.core.regionLen < o.addr + o.len) = false := by
          have hbEq : o.regionBase = st.core.regionBase := hspec.1
          have hlEq : o.regionLen = st.core.regionLen := hspec.2.1
          have hle : o.addr + o.len ≤ st.core.regionBase + st.core.regionLen := by
            rw [← hbEq, ← hlEq]
            exact hspec.2.2.2.2.2.2.2.2.2.1
          exact decide_eq_false (Nat.not_lt_of_ge hle)
        have hoob' : (st.core.outOfBounds || decide (U64_MOD ≤ o.addr + o.len) ||
            decide (st.core.regionBase + st.core.regionLen < o.addr + o.len)) = false := by
          rw [hoob, hnoOv, hnoEsc]
          rfl
        have hgm : guestMemViol
            ⟨st.core.regionBase, st.core.regionLen, st.core.accessCount + 1, o.addr + o.len,
             st.core.outOfBounds || decide (U64_MOD ≤ o.addr + o.len) ||
             decide (st.core.regionBase + st.core.regionLen < o.addr + o.len)⟩ = false := by
          unfold guestMemViol
          rw [hoob', hnoOv, hnoEsc]
          rfl
        dsimp only at hv'
        rw [hviol, hgm] at hv'
        exact ⟨hv', hoob'⟩
  intro st hreach
  exact (inv_holds_all_reachable (guestMemObsSys base len) _ hInv st hreach).1

/-- Monotonic access-counter tracking across `guestMemObsSys` (`ConstellationCore.Protocol.EpochMono`). -/
theorem guestMemObsSys_accessCount_mono (base len : Nat) :
    EpochMono (guestMemObsSys base len) (fun st => st.core.accessCount) := by
  intro st st' hstep
  rcases st' with ⟨core', viol'⟩
  rcases hstep with ⟨hraw, _⟩
  cases hraw with
  | access _ _ _ _ =>
    exact Nat.le_succ st.core.accessCount

end FirecrackerCodeCert.Proofs.GuestMemory
