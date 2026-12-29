import FirecrackerCodeCert

/-!
# Complete Axiom Audit (`VerifyAxioms.lean`)

Audits all 59 public project-owned theorems across Pillars P1–P5, `VectorSchema`,
and `BugInjection` (`M1`–`M4`), strictly enforcing `<= {propext}`
(`42` zero-axiom `[]`, `17` `[propext]`, `0` `Classical.choice`, `0` `Quot.sound`,
`0` `sorryAx`, `0` `native_decide`).
-/

/-! ### Pillar 1: `GuestMemoryProofs` (`5 []`, `3 [propext]`) -/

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

/-! ### Pillar 2: `VirtioChainProofs` (`10 []`, `0 [propext]`) -/

/-- info: 'FirecrackerCodeCert.Proofs.VirtioChain.walkDescChainAux_steps_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.VirtioChain.walkDescChainAux_steps_le

/-- info: 'FirecrackerCodeCert.Proofs.VirtioChain.walkDescChain_steps_le_queueSize' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.VirtioChain.walkDescChain_steps_le_queueSize

/-- info: 'FirecrackerCodeCert.Proofs.VirtioChain.walkDescChainAux_bytes_lt_u32' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.VirtioChain.walkDescChainAux_bytes_lt_u32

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

/-! ### Pillar 3: `VirtioIndirectWrapProofs` (`5 []`, `3 [propext]`) -/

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

/-- info: 'FirecrackerCodeCert.Proofs.VirtioIndirectWrap.checkIndirectTable_rejects_already_indirect' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.VirtioIndirectWrap.checkIndirectTable_rejects_already_indirect

/-- info: 'FirecrackerCodeCert.Proofs.VirtioIndirectWrap.evalIndirectWrap_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.VirtioIndirectWrap.evalIndirectWrap_safe

/-! ### Pillar 4: `SeccompRateLimiterProofs` (`4 []`, `5 [propext]`) -/

/-- info: 'FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalCompiledSeccomp_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalCompiledSeccomp_exact

/-- info: 'FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalCompiledSeccomp_wrong_arch_kills' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalCompiledSeccomp_wrong_arch_kills

/-- info: 'FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalCompiledSeccomp_unlisted_kills' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalCompiledSeccomp_unlisted_kills

/-- info: 'FirecrackerCodeCert.Proofs.SeccompRateLimiter.tokenBucketClamp_le_cap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.SeccompRateLimiter.tokenBucketClamp_le_cap

/-- info: 'FirecrackerCodeCert.Proofs.SeccompRateLimiter.tokenBucketAutoReplenish_bounded' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.SeccompRateLimiter.tokenBucketAutoReplenish_bounded

/-- info: 'FirecrackerCodeCert.Proofs.SeccompRateLimiter.tokenBucketForceReplenish_bounded' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.SeccompRateLimiter.tokenBucketForceReplenish_bounded

/-- info: 'FirecrackerCodeCert.Proofs.SeccompRateLimiter.tokenBucketReduce_bounded' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.SeccompRateLimiter.tokenBucketReduce_bounded

/-- info: 'FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalSeccompRate_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.SeccompRateLimiter.evalSeccompRate_safe

/-- info: 'FirecrackerCodeCert.Proofs.SeccompRateLimiter.seccomp_layer_restriction_monotone' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.SeccompRateLimiter.seccomp_layer_restriction_monotone

/-! ### Pillar 5: `Compositional` (`3 []`, `3 [propext]`) -/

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

/-- info: 'FirecrackerCodeCert.Proofs.Compositional.firecracker_bugcert_dual_tcb_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.Compositional.firecracker_bugcert_dual_tcb_bridge

/-- info: 'FirecrackerCodeCert.Proofs.Compositional.firecracker_memLayout_trustedClosure_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Proofs.Compositional.firecracker_memLayout_trustedClosure_bridge

/-! ### `VectorSchema` (`2 []`, `1 [propext]`) -/

/-- info: 'FirecrackerCodeCert.Spec.allGoldenVectors_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Spec.allGoldenVectors_length

/-- info: 'FirecrackerCodeCert.Spec.allGoldenVectors_accept_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Spec.allGoldenVectors_accept_count

/-- info: 'FirecrackerCodeCert.Spec.allGoldenVectors_parity_certified' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FirecrackerCodeCert.Spec.allGoldenVectors_parity_certified

/-! ### `BugInjection` (`13 []`, `2 [propext]`) -/

/-- info: 'BugInjection.Mutants.M1_VmMemWrappingGpaAdd.clean_safe_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M1_VmMemWrappingGpaAdd.clean_safe_all

/-- info: 'BugInjection.Mutants.M1_VmMemWrappingGpaAdd.nonvacuous_separation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M1_VmMemWrappingGpaAdd.nonvacuous_separation

/-- info: 'BugInjection.Mutants.M1_VmMemWrappingGpaAdd.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M1_VmMemWrappingGpaAdd.buggy_not_safe

/-- info: 'BugInjection.Mutants.M2_VirtioDropChainTtlCycle.clean_safe_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M2_VirtioDropChainTtlCycle.clean_safe_all

/-- info: 'BugInjection.Mutants.M2_VirtioDropChainTtlCycle.nonvacuous_separation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M2_VirtioDropChainTtlCycle.nonvacuous_separation

/-- info: 'BugInjection.Mutants.M2_VirtioDropChainTtlCycle.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M2_VirtioDropChainTtlCycle.buggy_not_safe

/-- info: 'BugInjection.Mutants.M3_VirtioAllowNestedIndirect.clean_safe_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M3_VirtioAllowNestedIndirect.clean_safe_all

/-- info: 'BugInjection.Mutants.M3_VirtioAllowNestedIndirect.nonvacuous_separation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M3_VirtioAllowNestedIndirect.nonvacuous_separation

/-- info: 'BugInjection.Mutants.M3_VirtioAllowNestedIndirect.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M3_VirtioAllowNestedIndirect.buggy_not_safe

/-- info: 'BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow.clean_safe_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow.clean_safe_all

/-- info: 'BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow.nonvacuous_separation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow.nonvacuous_separation

/-- info: 'BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow.buggy_not_safe

/-- info: 'BugInjection.all_four_bugs_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.all_four_bugs_disproved

/-- info: 'BugInjection.all_four_bugs_nonvacuous' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.all_four_bugs_nonvacuous

/-- info: 'BugInjection.liveBugSlots_all_pass' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BugInjection.liveBugSlots_all_pass
