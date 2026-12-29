import FirecrackerCodeCert

/-!
# Palomar Verification Challenge (`Challenge.lean`)

Minimal-import challenge file restating all certified headline examples across
Pillars P1–P5 (`vm-memory` wrap-free GPA containment, `virtio-queue` acyclic
TTL-bounded split-ring traversal, VirtIO 1.2 indirect non-nesting & `u16` wrap
safety, Firecracker seccomp-BPF fail-closed kill & `TokenBucket` conservation,
end-to-end MicroVM isolation crown, `ConstellationCore v3.0.0` bridges, 128-vector
parity, and all 4 `BugInjection` slots `M1`–`M4`), with exact 1:1 `#guard_msgs`
axiom pins (`<= {propext}`, `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`).
-/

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
open FirecrackerCodeCert.Proofs.Compositional

/-! ### Pillar 1: `vm-memory` Wrap-Free Guest Physical Address Containment -/

example (a b s : Nat) :
    checkedAddU64 a b = some s ↔ a + b < U64_MOD ∧ s = a + b :=
  checkedAddU64_eq_some_iff a b s

example (a b : Nat) (h : U64_MOD ≤ a + b) :
    checkedAddU64 a b = none :=
  checkedAddU64_overflow_none a b h

example (a b d : Nat) :
    checkedSubU64 a b = some d ↔ b ≤ a ∧ d = a - b :=
  checkedSubU64_eq_some_iff a b d

example (req : GuestRangeReq) :
    GuestAddrWrapFreeContainment req.regionBase req.regionLen req.addr req.len
      (evalGuestRange req) :=
  evalGuestRange_safe req

example (b1 l1 b2 l2 : Nat) (h : checkTwoRegionsDisjoint b1 l1 b2 l2 = true) :
    0 < l1 ∧ 0 < l2 ∧ b1 + l1 < U64_MOD ∧ b2 + l2 < U64_MOD ∧ spansDisjoint b1 l1 b2 :=
  checkTwoRegionsDisjoint_sound b1 l1 b2 l2 h

example (regionLen baseOff subOff subLen align : Nat)
    (h : checkAlignedGuestMmap regionLen baseOff subOff subLen align = true) :
    (0 < align ∧ ∃ k, align = 2 ^ k) ∧
    baseOff % align = 0 ∧
    subOff % align = 0 ∧
    noOverflowWindow (baseOff + subOff) subLen regionLen :=
  checkAlignedGuestMmap_sound regionLen baseOff subOff subLen align h

example (base len : Nat) :
    ∀ st, Reachable (guestMemObsSys base len) st → noViolation st :=
  guestMemObsSys_all_reachable_safe base len

example (base len : Nat) :
    EpochMono (guestMemObsSys base len) (fun st => st.core.accessCount) :=
  guestMemObsSys_accessCount_mono base len

/-! ### Pillar 2: `virtio-queue` Acyclic TTL-Bounded Split-Ring Descriptor Chains -/

example (table : List SplitDesc) (queueSize headIdx : Nat) :
    (walkDescChain table queueSize headIdx).stepsTaken ≤ queueSize :=
  walkDescChain_steps_le_queueSize table queueSize headIdx

example (table : List SplitDesc) (queueSize headIdx : Nat) :
    (walkDescChain table queueSize headIdx).totalBytes < U32_MOD :=
  walkDescChain_bytes_lt_u32 table queueSize headIdx

example (table : List SplitDesc) (queueSize headIdx : Nat) (hoob : queueSize ≤ headIdx) :
    (walkDescChain table queueSize headIdx).terminatedAcyclic = false :=
  walkDescChain_oob_head_fails table queueSize headIdx hoob

example (d : SplitDesc) (rest : List SplitDesc) (queueSize : Nat)
    (hnext : d.hasNext = true) (hloop : d.nextIdx = 0) (ttl steps bytes : Nat) :
    (walkDescChainAux (d :: rest) queueSize ttl 0 steps bytes).terminatedAcyclic = false :=
  walkDescChainAux_self_loop_false d rest queueSize hnext hloop ttl steps bytes

example (req : DescChainReq) :
    VirtioDescChainAcyclicBounded req.queueSize req.headIdx req.stepsTaken
      req.totalBytes req.terminatedAcyclic (evalDescChain req) :=
  evalDescChain_safe req

example (table : List SplitDesc) (queueSize headIdx : Nat) :
    VirtioDescChainAcyclicBounded queueSize headIdx
      (walkDescChain table queueSize headIdx).stepsTaken
      (walkDescChain table queueSize headIdx).totalBytes
      (walkDescChain table queueSize headIdx).terminatedAcyclic
      (evalTableChain table queueSize headIdx) :=
  evalTableChain_safe table queueSize headIdx

example (qSize : Nat) :
    ∀ st, Reachable (virtioChainObsSys qSize) st → noViolation st :=
  virtioChainObsSys_all_reachable_safe qSize

example (qSize : Nat) :
    EpochMono (virtioChainObsSys qSize) (fun st => st.core.chainsProcessed) :=
  virtioChainObsSys_chainsProcessed_mono qSize

/-! ### Pillar 3: VirtIO 1.2 Indirect Table Non-Nesting & `u16` Wrap Safety -/

example (avail nextAvail : Nat) :
    wrappingSubU16 avail nextAvail < U16_MOD :=
  wrappingSubU16_lt_u16 avail nextAvail

example (x : Nat) : wrappingSubU16 x x = 0 :=
  wrappingSubU16_self x

example :
    wrappingSubU16 0 65535 = 1 ∧ wrappingSubU16 3 65535 = 4 ∧ wrappingSubU16 15 65528 = 23 :=
  wrappingSubU16_wrap_boundary

example (qSize maxSize : Nat) (h : validQueueSize qSize maxSize = true) :
    0 < qSize ∧ qSize ≤ maxSize ∧ maxSize ≤ VIRTIO_MAX_QUEUE_SIZE ∧ ∃ k, qSize = 2 ^ k :=
  validQueueSize_sound qSize maxSize h

example (alreadyIndirect nestedIndirect : Bool) (indirectLen : Nat)
    (h : checkIndirectTable alreadyIndirect nestedIndirect indirectLen = true) :
    alreadyIndirect = false ∧
    nestedIndirect = false ∧
    0 < indirectLen ∧
    indirectLen % VIRTIO_DESC_ALIGN = 0 ∧
    (indirectLen / VIRTIO_DESC_ALIGN) * VIRTIO_DESC_ALIGN = indirectLen ∧
    indirectLen / VIRTIO_DESC_ALIGN ≤ U16_MAX :=
  checkIndirectTable_sound alreadyIndirect nestedIndirect indirectLen h

example (alreadyIndirect : Bool) (indirectLen : Nat) :
    checkIndirectTable alreadyIndirect true indirectLen = false :=
  checkIndirectTable_rejects_nested alreadyIndirect indirectLen

example (req : IndirectWrapReq) :
    VirtioIndirectNonNestedAndWrapSafe req.queueSize req.availIdx req.nextAvail
      req.indirectLen req.isIndirect req.nestedIndirect (evalIndirectWrap req) :=
  evalIndirectWrap_safe req

/-! ### Pillar 4: Firecracker Seccomp-BPF Fail-Closed Kill & `TokenBucket` Conservation -/

example (expectedArch : Nat) (allowlist : List Nat) (inp : SeccompInput) :
    evalCompiledSeccomp expectedArch allowlist inp =
      cond (decide (inp.arch = expectedArch) && syscallInList inp.syscallNr allowlist)
        SECCOMP_RET_ALLOW SECCOMP_RET_KILL_PROCESS :=
  evalCompiledSeccomp_exact expectedArch allowlist inp

example (expectedArch : Nat) (allowlist : List Nat) (inp : SeccompInput)
    (hne : inp.arch ≠ expectedArch) :
    evalCompiledSeccomp expectedArch allowlist inp = SECCOMP_RET_KILL_PROCESS :=
  evalCompiledSeccomp_wrong_arch_kills expectedArch allowlist inp hne

example (expectedArch : Nat) (allowlist : List Nat) (inp : SeccompInput)
    (hnot : syscallInList inp.syscallNr allowlist = false) :
    evalCompiledSeccomp expectedArch allowlist inp = SECCOMP_RET_KILL_PROCESS :=
  evalCompiledSeccomp_unlisted_kills expectedArch allowlist inp hnot

example (tb : TokenBucketModel) (elapsedNs : Nat) :
    (tokenBucketAutoReplenish tb elapsedNs).size = tb.size ∧
    (tokenBucketAutoReplenish tb elapsedNs).initialBurst = tb.initialBurst ∧
    (tokenBucketAutoReplenish tb elapsedNs).budget ≤ tb.size ∧
    (tokenBucketAutoReplenish tb elapsedNs).burst = tb.burst :=
  tokenBucketAutoReplenish_bounded tb elapsedNs

example (tb : TokenBucketModel) (tokens : Nat)
    (hb : tb.budget ≤ tb.size) (hbu : tb.burst ≤ tb.initialBurst) :
    (tokenBucketForceReplenish tb tokens).size = tb.size ∧
    (tokenBucketForceReplenish tb tokens).initialBurst = tb.initialBurst ∧
    (tokenBucketForceReplenish tb tokens).budget ≤ tb.size ∧
    (tokenBucketForceReplenish tb tokens).burst ≤ tb.initialBurst :=
  tokenBucketForceReplenish_bounded tb tokens hb hbu

example (req : SeccompRateReq) :
    SeccompBpfDefaultKillAndTokenConservation req.arch req.expectedArch req.syscallNr
      (syscallInList req.syscallNr req.allowlist)
      req.bucketSize req.initialBurst req.refillTimeMs (evalSeccompRate req) :=
  evalSeccompRate_safe req

example (allowlist table : List Nat) (layers : List RightsMask) (extra : RightsMask) :
    rightsSubset
      (effectiveRights (toSyscallRightsMask allowlist table) (layers ++ [extra]))
      (effectiveRights (toSyscallRightsMask allowlist table) layers) :=
  seccomp_layer_restriction_monotone allowlist table layers extra

/-! ### Pillar 5: Compositional MicroVM Crown, Dual-TCB, Canon Bridges & 128-Vector Parity -/

example (tier1Loc projOwnedLoc vendorLoc : Nat)
    (ht1 : 0 < tier1Loc) (hproj : tier1Loc * 20 ≤ projOwnedLoc) (hven : 0 < vendorLoc) :
    FirecrackerDualTcbDominance tier1Loc projOwnedLoc vendorLoc ∧
    tier1Loc * projOwnedLoc ≤ tier1Loc * (projOwnedLoc + vendorLoc) :=
  antiGoodhart_dualTcb_dominates tier1Loc projOwnedLoc vendorLoc ht1 hproj hven

example : ¬ FirecrackerDualTcbDominance 10 100 20000 :=
  antiGoodhart_gaming_control_rejected

example (r1 : GuestRangeReq) (r2 : DescChainReq)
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
  firecracker_end_to_end_crown r1 r2 r3 r4 tier1Loc projOwnedLoc vendorLoc ht1 hproj hven

example :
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
        80 6000 22000 :=
  firecracker_crown_inhabited

example (regionLen baseOff subOff subLen align : Nat) (k6 : QedLeafInputs)
    (hm : checkAlignedGuestMmap regionLen baseOff subOff subLen align = true)
    (hk6 : evalQedLeafGate k6 = true) :
    (0 < align ∧ ∃ k, align = 2 ^ k) ∧
    noOverflowWindow (baseOff + subOff) subLen regionLen ∧
    k6.smuggledCount = 0 ∧
    k6.forbiddenAxioms = 0 ∧
    k6.incompleteCount = 0 :=
  firecracker_memLayout_trustedClosure_bridge regionLen baseOff subOff subLen align k6 hm hk6

example : allGoldenVectors.length = 128 :=
  allGoldenVectors_length

example : countFcAccept allGoldenVectors = 64 :=
  allGoldenVectors_accept_count

example : allFcParityOk allGoldenVectors = true :=
  allGoldenVectors_parity_certified

/-! ### BugInjection (`M1`–`M4`) -/

example : ¬ (∀ req, BugInjection.Mutants.M1_VmMemWrappingGpaAdd.m1BuggySafe req = true) :=
  BugInjection.Mutants.M1_VmMemWrappingGpaAdd.buggy_not_safe

example : ¬ (∀ inp, BugInjection.Mutants.M2_VirtioDropChainTtlCycle.m2BuggySafe inp = true) :=
  BugInjection.Mutants.M2_VirtioDropChainTtlCycle.buggy_not_safe

example : ¬ (∀ req, BugInjection.Mutants.M3_VirtioAllowNestedIndirect.m3BuggySafe req = true) :=
  BugInjection.Mutants.M3_VirtioAllowNestedIndirect.buggy_not_safe

example : ¬ (∀ req, BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow.m4BuggySafe req = true) :=
  BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow.buggy_not_safe

example :
    (¬ ∀ req, BugInjection.Mutants.M1_VmMemWrappingGpaAdd.m1BuggySafe req = true) ∧
    (¬ ∀ inp, BugInjection.Mutants.M2_VirtioDropChainTtlCycle.m2BuggySafe inp = true) ∧
    (¬ ∀ req, BugInjection.Mutants.M3_VirtioAllowNestedIndirect.m3BuggySafe req = true) ∧
    (¬ ∀ req, BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow.m4BuggySafe req = true) :=
  BugInjection.all_four_bugs_disproved

example : allSlotsPass BugInjection.liveBugSlots = true :=
  BugInjection.liveBugSlots_all_pass

/-! ### Exact `#guard_msgs` Axiom Pins (44 pins: 29 `[]`, 15 `[propext]`) -/

/-- info: 'FirecrackerCodeCert.Proofs.GuestMemory.checkedAddU64_eq_some_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.GuestMemory.checkedAddU64_eq_some_iff

/-- info: 'FirecrackerCodeCert.Proofs.GuestMemory.checkedAddU64_overflow_none' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.GuestMemory.checkedAddU64_overflow_none

/-- info: 'FirecrackerCodeCert.Proofs.GuestMemory.checkedSubU64_eq_some_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.GuestMemory.checkedSubU64_eq_some_iff

/-- info: 'FirecrackerCodeCert.Proofs.GuestMemory.evalGuestRange_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.GuestMemory.evalGuestRange_safe

/-- info: 'FirecrackerCodeCert.Proofs.GuestMemory.checkTwoRegionsDisjoint_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.GuestMemory.checkTwoRegionsDisjoint_sound

/-- info: 'FirecrackerCodeCert.Proofs.GuestMemory.checkAlignedGuestMmap_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.GuestMemory.checkAlignedGuestMmap_sound

/-- info: 'FirecrackerCodeCert.Proofs.GuestMemory.guestMemObsSys_all_reachable_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.GuestMemory.guestMemObsSys_all_reachable_safe

/-- info: 'FirecrackerCodeCert.Proofs.GuestMemory.guestMemObsSys_accessCount_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.GuestMemory.guestMemObsSys_accessCount_mono

/-- info: 'FirecrackerCodeCert.Proofs.VirtioChain.walkDescChain_steps_le_queueSize' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.VirtioChain.walkDescChain_steps_le_queueSize

/-- info: 'FirecrackerCodeCert.Proofs.VirtioChain.walkDescChain_bytes_lt_u32' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.VirtioChain.walkDescChain_bytes_lt_u32

/-- info: 'FirecrackerCodeCert.Proofs.VirtioChain.walkDescChain_oob_head_fails' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.VirtioChain.walkDescChain_oob_head_fails

/-- info: 'FirecrackerCodeCert.Proofs.VirtioChain.walkDescChainAux_self_loop_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.VirtioChain.walkDescChainAux_self_loop_false

/-- info: 'FirecrackerCodeCert.Proofs.VirtioChain.evalDescChain_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.VirtioChain.evalDescChain_safe

/-- info: 'FirecrackerCodeCert.Proofs.VirtioChain.evalTableChain_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.VirtioChain.evalTableChain_safe

/-- info: 'FirecrackerCodeCert.Proofs.VirtioChain.virtioChainObsSys_all_reachable_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.VirtioChain.virtioChainObsSys_all_reachable_safe

/-- info: 'FirecrackerCodeCert.Proofs.VirtioChain.virtioChainObsSys_chainsProcessed_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.VirtioChain.virtioChainObsSys_chainsProcessed_mono

/-- info: 'FirecrackerCodeCert.Proofs.VirtioIndirectWrap.wrappingSubU16_lt_u16' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.VirtioIndirectWrap.wrappingSubU16_lt_u16

/-- info: 'FirecrackerCodeCert.Proofs.VirtioIndirectWrap.wrappingSubU16_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.VirtioIndirectWrap.wrappingSubU16_self

/-- info: 'FirecrackerCodeCert.Proofs.VirtioIndirectWrap.wrappingSubU16_wrap_boundary' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.VirtioIndirectWrap.wrappingSubU16_wrap_boundary

/-- info: 'FirecrackerCodeCert.Proofs.VirtioIndirectWrap.validQueueSize_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.VirtioIndirectWrap.validQueueSize_sound

/-- info: 'FirecrackerCodeCert.Proofs.VirtioIndirectWrap.checkIndirectTable_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.VirtioIndirectWrap.checkIndirectTable_sound

/-- info: 'FirecrackerCodeCert.Proofs.VirtioIndirectWrap.checkIndirectTable_rejects_nested' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.VirtioIndirectWrap.checkIndirectTable_rejects_nested

/-- info: 'FirecrackerCodeCert.Proofs.VirtioIndirectWrap.evalIndirectWrap_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.VirtioIndirectWrap.evalIndirectWrap_safe

/-- info: 'FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalCompiledSeccomp_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalCompiledSeccomp_exact

/-- info: 'FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalCompiledSeccomp_wrong_arch_kills' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalCompiledSeccomp_wrong_arch_kills

/-- info: 'FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalCompiledSeccomp_unlisted_kills' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalCompiledSeccomp_unlisted_kills

/-- info: 'FirecrackerCodeCert.Proofs.SeccompRateLimiter.tokenBucketAutoReplenish_bounded' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.SeccompRateLimiter.tokenBucketAutoReplenish_bounded

/-- info: 'FirecrackerCodeCert.Proofs.SeccompRateLimiter.tokenBucketForceReplenish_bounded' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.SeccompRateLimiter.tokenBucketForceReplenish_bounded

/-- info: 'FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalSeccompRate_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalSeccompRate_safe

/-- info: 'FirecrackerCodeCert.Proofs.SeccompRateLimiter.seccomp_layer_restriction_monotone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.SeccompRateLimiter.seccomp_layer_restriction_monotone

/-- info: 'FirecrackerCodeCert.Proofs.Compositional.antiGoodhart_dualTcb_dominates' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.Compositional.antiGoodhart_dualTcb_dominates

/-- info: 'FirecrackerCodeCert.Proofs.Compositional.antiGoodhart_gaming_control_rejected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.Compositional.antiGoodhart_gaming_control_rejected

/-- info: 'FirecrackerCodeCert.Proofs.Compositional.firecracker_end_to_end_crown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.Compositional.firecracker_end_to_end_crown

/-- info: 'FirecrackerCodeCert.Proofs.Compositional.firecracker_crown_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.Compositional.firecracker_crown_inhabited

/-- info: 'FirecrackerCodeCert.Proofs.Compositional.firecracker_memLayout_trustedClosure_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.Compositional.firecracker_memLayout_trustedClosure_bridge

/-- info: 'FirecrackerCodeCert.Spec.allGoldenVectors_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Spec.allGoldenVectors_length

/-- info: 'FirecrackerCodeCert.Spec.allGoldenVectors_accept_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Spec.allGoldenVectors_accept_count

/-- info: 'FirecrackerCodeCert.Spec.allGoldenVectors_parity_certified' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Spec.allGoldenVectors_parity_certified

/-- info: 'BugInjection.Mutants.M1_VmMemWrappingGpaAdd.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M1_VmMemWrappingGpaAdd.buggy_not_safe

/-- info: 'BugInjection.Mutants.M2_VirtioDropChainTtlCycle.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M2_VirtioDropChainTtlCycle.buggy_not_safe

/-- info: 'BugInjection.Mutants.M3_VirtioAllowNestedIndirect.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M3_VirtioAllowNestedIndirect.buggy_not_safe

/-- info: 'BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow.buggy_not_safe

/-- info: 'BugInjection.all_four_bugs_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.all_four_bugs_disproved

/-- info: 'BugInjection.liveBugSlots_all_pass' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.liveBugSlots_all_pass
