import Vendor.ConstellationCoreSingle
import FirecrackerCodeCert.Spec.Types
import FirecrackerCodeCert.Spec.SecuritySpec
import FirecrackerCodeCert.Spec.GuestMemory
import FirecrackerCodeCert.Spec.VirtioChain
import FirecrackerCodeCert.Spec.VirtioIndirectWrap
import FirecrackerCodeCert.Spec.SeccompRateLimiter
import FirecrackerCodeCert.Proofs.GuestMemoryProofs
import FirecrackerCodeCert.Proofs.VirtioChainProofs
import FirecrackerCodeCert.Proofs.VirtioIndirectWrapProofs
import FirecrackerCodeCert.Proofs.SeccompRateLimiterProofs

/-!
# Pillar 5 Proofs: End-to-End MicroVM Isolation Crown, Dual-TCB & `ConstellationCore v3.0.0` Bridges

Zero `def`/`structure`/`inductive` declarations (100% Palomar Kernel #6 clean;
never imports `BugInjection.*`). Strictly `<= {propext}` (`0` `Classical.choice`,
`0` `Quot.sound`, `0` `sorry`).
-/

namespace FirecrackerCodeCert.Proofs.Compositional

open ConstellationCore.ByteSec
open ConstellationCore.MemLayout
open ConstellationCore.OSKernel
open ConstellationCore.Protocol
open ConstellationCore.BugCert
open ConstellationCore.TrustedClosure
open FirecrackerCodeCert.Spec
open FirecrackerCodeCert.Proofs.GuestMemory
open FirecrackerCodeCert.Proofs.VirtioChain
open FirecrackerCodeCert.Proofs.VirtioIndirectWrap
open FirecrackerCodeCert.Proofs.SeccompRateLimiter

/-- Anti-Goodhart Dual-TCB ex-vendor dominance:
    enforcing `tier1Loc * 20 <= projOwnedLoc` (`<= 5.0%` ex-vendor) strictly dominates
    the 5-strata inclusive ratio (`tier1Loc * 20 < projOwnedLoc + vendorLoc`) whenever `vendorLoc > 0`,
    and aligns with `ConstellationCore.TrustedClosure.betaLoc_inclusive_le_ex_vendor`. -/
theorem antiGoodhart_dualTcb_dominates
    (tier1Loc projOwnedLoc vendorLoc : Nat)
    (ht1 : 0 < tier1Loc) (hproj : tier1Loc * 20 ≤ projOwnedLoc) (hven : 0 < vendorLoc) :
    FirecrackerDualTcbDominance tier1Loc projOwnedLoc vendorLoc ∧
    tier1Loc * projOwnedLoc ≤ tier1Loc * (projOwnedLoc + vendorLoc) := by
  have hstrict : tier1Loc * 20 < projOwnedLoc + vendorLoc :=
    Nat.lt_of_le_of_lt hproj (Nat.lt_add_of_pos_right hven)
  exact ⟨⟨ht1, hproj, hven, hstrict⟩,
         betaLoc_inclusive_le_ex_vendor tier1Loc projOwnedLoc vendorLoc⟩

/-- Anti-Goodhart gaming control: a 10% project-owned Tier-1 breach (`10 * 20 > 100`)
    cannot be rescued by adding `20,000` vendored LOC to the denominator. -/
theorem antiGoodhart_gaming_control_rejected :
    ¬ FirecrackerDualTcbDominance 10 100 20000 := by
  intro h
  have hle : 200 ≤ 100 := h.2.1
  exact Nat.not_le_of_lt (by decide : 100 < 200) hle

/-- **Master Four-Pillar + Dual-TCB MicroVM Isolation Crown**:
    simultaneously certifies `vm-memory` wrap-free GPA containment (`P1`),
    `virtio-queue` acyclic TTL-bounded split-ring traversal (`P2`),
    VirtIO 1.2 indirect non-nesting & `u16` avail-ring wrap safety (`P3`),
    Firecracker seccomp-BPF fail-closed kill & `TokenBucket` conservation (`P4`),
    and Anti-Goodhart Dual-TCB dominance (`P5`) across arbitrary inputs. -/
theorem firecracker_end_to_end_crown
    (r1 : GuestRangeReq) (r2 : DescChainReq)
    (r3 : IndirectWrapReq) (r4 : SeccompRateReq)
    (tier1Loc projOwnedLoc vendorLoc : Nat)
    (ht1 : 0 < tier1Loc) (hproj : tier1Loc * 20 ≤ projOwnedLoc) (hven : 0 < vendorLoc) :
    FirecrackerEndToEndSafe
      r1.regionBase r1.regionLen r1.addr r1.len (evalGuestRange r1)
      r2.queueSize r2.headIdx r2.stepsTaken r2.totalBytes r2.terminatedAcyclic (evalDescChain r2)
      r3.queueSize r3.availIdx r3.nextAvail r3.indirectLen r3.isIndirect r3.nestedIndirect
      (evalIndirectWrap r3)
      r4.arch r4.expectedArch r4.syscallNr (syscallInList r4.syscallNr r4.allowlist)
      r4.bucketSize r4.initialBurst r4.refillTimeMs (evalSeccompRate r4)
      tier1Loc projOwnedLoc vendorLoc :=
  ⟨evalGuestRange_safe r1,
   evalDescChain_safe r2,
   evalIndirectWrap_safe r3,
   evalSeccompRate_safe r4,
   (antiGoodhart_dualTcb_dominates tier1Loc projOwnedLoc vendorLoc ht1 hproj hven).1⟩

/-- Constructive non-vacuity inhabitation witness demonstrating simultaneous live acceptance
    across all 4 MicroVM isolation evaluators and Anti-Goodhart Dual-TCB satisfaction. -/
theorem firecracker_crown_inhabited :
    ∃ (r1 : GuestRangeReq) (r2 : DescChainReq)
      (r3 : IndirectWrapReq) (r4 : SeccompRateReq)
      (o1 : GuestRangeOut) (o2 : DescChainOut)
      (o3 : IndirectWrapOut) (o4 : SeccompRateOut),
      evalGuestRange r1 = some o1 ∧
      evalDescChain r2 = some o2 ∧
      evalIndirectWrap r3 = some o3 ∧
      evalSeccompRate r4 = some o4 ∧
      FirecrackerEndToEndSafe
        r1.regionBase r1.regionLen r1.addr r1.len (some o1)
        r2.queueSize r2.headIdx r2.stepsTaken r2.totalBytes r2.terminatedAcyclic (some o2)
        r3.queueSize r3.availIdx r3.nextAvail r3.indirectLen r3.isIndirect r3.nestedIndirect (some o3)
        r4.arch r4.expectedArch r4.syscallNr (syscallInList r4.syscallNr r4.allowlist)
        r4.bucketSize r4.initialBurst r4.refillTimeMs (some o4)
        80 6000 22000 := by
  let r1 : GuestRangeReq :=
    { regionBase := 16, regionLen := 64, addr := 32, len := 16 }
  let r2 : DescChainReq :=
    { queueSize := 16, headIdx := 0, stepsTaken := 2, totalBytes := 128, terminatedAcyclic := true }
  let r3 : IndirectWrapReq :=
    { queueSize := 16, availIdx := 3, nextAvail := 65535,
      isIndirect := true, indirectLen := 64, nestedIndirect := false }
  let r4 : SeccompRateReq :=
    { arch := AUDIT_ARCH_X86_64, expectedArch := AUDIT_ARCH_X86_64, syscallNr := 1,
      allowlist := firecrackerCoreAllowlist, bucketSize := 100, initialBurst := 50,
      refillTimeMs := 10, reduceTokens := 20, elapsedNs := 0, forceAdd := 5 }
  have h1 : evalGuestRange r1 = some ⟨16, 64, 32, 16, 16⟩ := by decide
  have h2 : evalDescChain r2 = some ⟨16, 0, 2, 128, true⟩ := by decide
  have h3 : evalIndirectWrap r3 = some ⟨16, 4, true, 64, 4, false⟩ := by decide
  have h4 : evalSeccompRate r4 =
      some ⟨AUDIT_ARCH_X86_64, AUDIT_ARCH_X86_64, 1, SECCOMP_RET_ALLOW, 100, 50, 100, 35⟩ := by
    decide
  refine ⟨r1, r2, r3, r4, _, _, _, _, h1, h2, h3, h4, ?_⟩
  rw [← h1, ← h2, ← h3, ← h4]
  exact firecracker_end_to_end_crown r1 r2 r3 r4 80 6000 22000
    (by decide) (by decide) (by decide)

/-- Native `ConstellationCore.BugCert.AntiGoodhartDualTcbSpec` soundness bridge. -/
theorem firecracker_bugcert_dual_tcb_bridge (s : AntiGoodhartDualTcbSpec)
    (h : antiGoodhartDualTcbOk s = true) :
    s.leanSafe = true ∧ s.implSafe = true ∧ s.buggySafe = false ∧
    s.hasMutantWitness = true ∧ s.tcbParityOk = true :=
  antiGoodhartDualTcbOk_sound s h

/-- Native `ConstellationCore.TrustedClosure` Kernel #6 + `MemLayout` + `OSKernel` bridge:
    a passing `QedLeafInputs` gate paired with an aligned guest-RAM subrange guarantees
    zero smuggled constants, zero forbidden axioms, power-of-2 alignment, and overflow-free slice bounds. -/
theorem firecracker_memLayout_trustedClosure_bridge
    (regionLen baseOff subOff subLen align : Nat) (k6 : QedLeafInputs)
    (hm : checkAlignedGuestMmap regionLen baseOff subOff subLen align = true)
    (hk6 : evalQedLeafGate k6 = true) :
    (0 < align ∧ ∃ k, align = 2 ^ k) ∧
    noOverflowWindow (baseOff + subOff) subLen regionLen ∧
    k6.smuggledCount = 0 ∧
    k6.forbiddenAxioms = 0 ∧
    k6.incompleteCount = 0 := by
  have hms := checkAlignedGuestMmap_sound regionLen baseOff subOff subLen align hm
  have hq := evalQedLeafGate_sound k6 hk6
  exact ⟨hms.1, hms.2.2.2, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.1⟩

end FirecrackerCodeCert.Proofs.Compositional
