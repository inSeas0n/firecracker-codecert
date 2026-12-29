import Vendor.ConstellationCoreSingle
import FirecrackerCodeCert.Spec.Types
import FirecrackerCodeCert.Spec.GuestMemory
import FirecrackerCodeCert.Spec.VirtioChain
import FirecrackerCodeCert.Spec.VirtioIndirectWrap
import FirecrackerCodeCert.Spec.SeccompRateLimiter

/-!
# Deterministic 128-Vector Golden Suite (`VectorSchema.lean`)

Emits `128` deterministic accept + reject vectors (`32` per pillar across `P1`–`P4`;
`64` accept + `64` reject) rendered via `ConstellationCore.WireJson`.
Every vector's `lean_accept` is computed directly by the Tier-2 Lean evaluators and
proven equal to `expected_accept` via chunked zero-axiom `rfl` lemmas.
-/

namespace FirecrackerCodeCert.Spec

open ConstellationCore.WireJson
open ConstellationCore.WireJson.Golden

/-- Structured golden vector spanning all four `FirecrackerCodeCert` pillars. -/
inductive VectorPayload where
  | guestMem (regionBase regionLen addr len : Nat)
  | virtioChain (queueSize headIdx : Nat) (descs : List SplitDesc)
  | indirectWrap (queueSize availIdx nextAvail indirectLen : Nat)
      (isIndirect nestedIndirect : Bool)
  | seccompBpf (arch expectedArch syscallNr : Nat)
  | tokenBucket (bucketSize initialBurst refillTimeMs reduceTokens elapsedNs forceAdd : Nat)
  deriving DecidableEq, Repr

/-- Golden vector row combining identifier, pillar tag, engine, expected outcome, and payload. -/
structure FcGoldenRow where
  id : String
  pillar : String
  engine : String
  label : String
  expectedAccept : Bool
  payload : VectorPayload
  deriving DecidableEq, Repr

/-- Compute Lean Tier-2 boolean acceptance verdict directly from payload. -/
def evalVectorAccept : VectorPayload → Bool
  | .guestMem rb rl a l =>
    evalGuestRangeOk ⟨rb, rl, a, l⟩
  | .virtioChain qs hi descs =>
    evalTableChainOk descs qs hi
  | .indirectWrap qs av na ilen isInd nest =>
    evalIndirectWrapOk ⟨qs, av, na, isInd, ilen, nest⟩
  | .seccompBpf arch expArch nr =>
    Nat.beq (evalCompiledSeccomp expArch firecrackerCoreAllowlist ⟨arch, nr⟩) SECCOMP_RET_ALLOW
  | .tokenBucket sz ib rt red elap fadd =>
    match tokenBucketNew sz ib rt with
    | none => false
    | some tb0 =>
      let (acc, tb1) := tokenBucketReduce tb0 red elap
      let tb2 := tokenBucketForceReplenish tb1 fadd
      acc && decide (tb2.budget ≤ tb2.size) && decide (tb2.burst ≤ tb2.initialBurst)

/-- Compute deterministic expected secondary numeric outputs `(out1, out2)` for deep parity. -/
def evalVectorOutputs : VectorPayload → Nat × Nat
  | .guestMem rb rl a l =>
    match evalGuestRange ⟨rb, rl, a, l⟩ with
    | none => (0, 0)
    | some o => (o.relOffset, o.addr + o.len)
  | .virtioChain qs hi descs =>
    let r := walkDescChain descs qs hi
    if r.terminatedAcyclic then (r.stepsTaken, r.totalBytes) else (0, 0)
  | .indirectWrap qs av na ilen isInd nest =>
    match evalIndirectWrap ⟨qs, av, na, isInd, ilen, nest⟩ with
    | none => (wrappingSubU16 av na, 0)
    | some o => (o.pendingCount, o.tableEntries)
  | .seccompBpf arch expArch nr =>
    (evalCompiledSeccomp expArch firecrackerCoreAllowlist ⟨arch, nr⟩, 0)
  | .tokenBucket sz ib rt red elap fadd =>
    match tokenBucketNew sz ib rt with
    | none => (0, 0)
    | some tb0 =>
      let (_, tb1) := tokenBucketReduce tb0 red elap
      let tb2 := tokenBucketForceReplenish tb1 fadd
      (tb2.budget, tb2.burst)

/-- Single-row parity predicate asserting `evalVectorAccept row.payload = row.expectedAccept`. -/
def rowParityOk (r : FcGoldenRow) : Bool :=
  decide (evalVectorAccept r.payload = r.expectedAccept)

/-- All-rows parity check over a vector list. -/
def allFcParityOk : List FcGoldenRow → Bool
  | [] => true
  | r :: rs => rowParityOk r && allFcParityOk rs

/-- Count accepted vectors in a list. -/
def countFcAccept : List FcGoldenRow → Nat
  | [] => 0
  | r :: rs => (if r.expectedAccept then 1 else 0) + countFcAccept rs

/-- Pillar 1 (`vm-memory`): 32 vectors (16 accept + 16 reject). -/
def p1Vectors : List FcGoldenRow :=
  [ ⟨"V001", "P1", "rust", "p1_base0_small_read", true, .guestMem 0 65536 0 4096⟩
  , ⟨"V002", "P1", "rust", "p1_base0_mid_slice", true, .guestMem 0 65536 4096 8192⟩
  , ⟨"V003", "P1", "rust", "p1_base0_exact_end", true, .guestMem 0 65536 61440 4096⟩
  , ⟨"V004", "P1", "rust", "p1_base0_last_byte", true, .guestMem 0 65536 65535 1⟩
  , ⟨"V005", "P1", "rust", "p1_base0_full_region", true, .guestMem 0 65536 0 65536⟩
  , ⟨"V006", "P1", "rust", "p1_base4k_start", true, .guestMem 4096 16384 4096 1024⟩
  , ⟨"V007", "P1", "rust", "p1_base4k_exact_end", true, .guestMem 4096 16384 16384 4096⟩
  , ⟨"V008", "P1", "rust", "p1_base4k_last_byte", true, .guestMem 4096 16384 20479 1⟩
  , ⟨"V009", "P1", "rust", "p1_base1m_aligned", true, .guestMem 1048576 32768 1052672 4096⟩
  , ⟨"V010", "P1", "rust", "p1_base1m_unaligned", true, .guestMem 1048576 32768 1048579 17⟩
  , ⟨"V011", "P1", "rust", "p1_base1m_full", true, .guestMem 1048576 32768 1048576 32768⟩
  , ⟨"V012", "P1", "rust", "p1_high_gpa_4g", true, .guestMem 4294967296 8192 4294971392 4096⟩
  , ⟨"V013", "P1", "rust", "p1_high_gpa_near_top", true, .guestMem 18446744073709486080 4096 18446744073709486080 4096⟩
  , ⟨"V014", "P1", "rust", "p1_zero_len_interior", true, .guestMem 4096 16384 8192 0⟩
  , ⟨"V015", "P1", "rust", "p1_single_byte_region", true, .guestMem 8192 1 8192 1⟩
  , ⟨"V016", "P1", "rust", "p1_page_boundary_cross", true, .guestMem 4096 16384 8190 8⟩
  , ⟨"V017", "P1", "rust", "p1_rej_u64_wrap_m1_witness", false, .guestMem 0 65536 18446744073709551600 32⟩
  , ⟨"V018", "P1", "rust", "p1_rej_u64_max_plus_1", false, .guestMem 0 65536 18446744073709551615 1⟩
  , ⟨"V019", "P1", "rust", "p1_rej_u64_wrap_4k", false, .guestMem 4096 16384 18446744073709551600 4128⟩
  , ⟨"V020", "P1", "rust", "p1_rej_u64_wrap_exact_mod", false, .guestMem 0 4096 18446744073709551615 16⟩
  , ⟨"V021", "P1", "rust", "p1_rej_region_len_zero", false, .guestMem 4096 0 4096 1⟩
  , ⟨"V022", "P1", "rust", "p1_rej_region_end_u64_overflow", false, .guestMem 18446744073709547520 8192 18446744073709547520 16⟩
  , ⟨"V023", "P1", "rust", "p1_rej_before_region_base", false, .guestMem 4096 16384 4095 1⟩
  , ⟨"V024", "P1", "rust", "p1_rej_straddle_start", false, .guestMem 4096 16384 4092 16⟩
  , ⟨"V025", "P1", "rust", "p1_rej_one_past_end", false, .guestMem 4096 16384 20480 1⟩
  , ⟨"V026", "P1", "rust", "p1_rej_straddle_end_by_1", false, .guestMem 4096 16384 16384 4097⟩
  , ⟨"V027", "P1", "rust", "p1_rej_len_exceeds_region", false, .guestMem 0 4096 0 4097⟩
  , ⟨"V028", "P1", "rust", "p1_rej_far_oob_addr", false, .guestMem 0 65536 1048576 64⟩
  , ⟨"V029", "P1", "rust", "p1_rej_zero_addr_base_4k", false, .guestMem 4096 16384 0 4096⟩
  , ⟨"V030", "P1", "rust", "p1_rej_zero_len_at_exclusive_end", false, .guestMem 4096 16384 20480 0⟩
  , ⟨"V031", "P1", "rust", "p1_rej_single_byte_len2", false, .guestMem 8192 1 8192 2⟩
  , ⟨"V032", "P1", "rust", "p1_rej_region_wrap_exact", false, .guestMem 18446744073709551610 16 18446744073709551610 4⟩ ]

/-- Pillar 2 (`virtio-queue` split-ring descriptor chain): 32 vectors (16 accept + 16 reject). -/
def p2Vectors : List FcGoldenRow :=
  [ ⟨"V033", "P2", "rust", "p2_single_desc_head0", true,
      .virtioChain 4 0 [⟨4096, 512, false, 0⟩]⟩
  , ⟨"V034", "P2", "rust", "p2_two_desc_chain", true,
      .virtioChain 4 0 [⟨4096, 512, true, 1⟩, ⟨8192, 1024, false, 0⟩]⟩
  , ⟨"V035", "P2", "rust", "p2_three_desc_chain", true,
      .virtioChain 4 0 [⟨4096, 256, true, 1⟩, ⟨8192, 256, true, 2⟩, ⟨12288, 512, false, 0⟩]⟩
  , ⟨"V036", "P2", "rust", "p2_full_queue_size_4", true,
      .virtioChain 4 0 [⟨4096, 64, true, 1⟩, ⟨8192, 64, true, 2⟩, ⟨12288, 64, true, 3⟩, ⟨16384, 64, false, 0⟩]⟩
  , ⟨"V037", "P2", "rust", "p2_nonzero_head_idx_2", true,
      .virtioChain 4 2 [⟨4096, 64, false, 0⟩, ⟨8192, 64, false, 0⟩, ⟨12288, 512, true, 3⟩, ⟨16384, 512, false, 0⟩]⟩
  , ⟨"V038", "P2", "rust", "p2_reverse_order_chain", true,
      .virtioChain 4 3 [⟨4096, 128, false, 0⟩, ⟨8192, 128, true, 0⟩, ⟨12288, 128, true, 1⟩, ⟨16384, 128, true, 2⟩]⟩
  , ⟨"V039", "P2", "rust", "p2_noncontiguous_hops", true,
      .virtioChain 8 5 [⟨4096, 64, false, 0⟩, ⟨8192, 64, false, 0⟩, ⟨12288, 256, false, 0⟩,
        ⟨16384, 64, false, 0⟩, ⟨20480, 64, false, 0⟩, ⟨24576, 1024, true, 2⟩]⟩
  , ⟨"V040", "P2", "rust", "p2_zero_len_desc_ok", true,
      .virtioChain 4 0 [⟨4096, 0, true, 1⟩, ⟨8192, 128, false, 0⟩]⟩
  , ⟨"V041", "P2", "rust", "p2_queue_size_2_full", true,
      .virtioChain 2 0 [⟨4096, 1024, true, 1⟩, ⟨8192, 2048, false, 0⟩]⟩
  , ⟨"V042", "P2", "rust", "p2_queue_size_2_head1", true,
      .virtioChain 2 1 [⟨4096, 1024, false, 0⟩, ⟨8192, 512, false, 0⟩]⟩
  , ⟨"V043", "P2", "rust", "p2_near_u32_max_ok", true,
      .virtioChain 4 0 [⟨4096, 2147483647, true, 1⟩, ⟨8192, 2147483648, false, 0⟩]⟩
  , ⟨"V044", "P2", "rust", "p2_queue_size_16_head15", true,
      .virtioChain 16 0 [⟨4096, 512, false, 0⟩]⟩
  , ⟨"V045", "P2", "rust", "p2_queue_size_8_chain_5", true,
      .virtioChain 8 0 [⟨4096, 32, true, 1⟩, ⟨8192, 32, true, 2⟩, ⟨12288, 32, true, 3⟩,
        ⟨16384, 32, true, 4⟩, ⟨20480, 32, false, 0⟩]⟩
  , ⟨"V046", "P2", "rust", "p2_single_desc_u32_max", true,
      .virtioChain 4 0 [⟨4096, 4294967295, false, 0⟩]⟩
  , ⟨"V047", "P2", "rust", "p2_skip_middle_idx", true,
      .virtioChain 4 0 [⟨4096, 100, true, 3⟩, ⟨8192, 999, true, 1⟩, ⟨12288, 999, true, 2⟩, ⟨16384, 200, false, 0⟩]⟩
  , ⟨"V048", "P2", "rust", "p2_queue_size_32_two_hops", true,
      .virtioChain 32 0 [⟨4096, 4096, true, 1⟩, ⟨8192, 4096, false, 0⟩]⟩
  , ⟨"V049", "P2", "rust", "p2_rej_self_loop_0", false,
      .virtioChain 4 0 [⟨4096, 64, true, 0⟩]⟩
  , ⟨"V050", "P2", "rust", "p2_rej_two_cycle_m2_witness", false,
      .virtioChain 4 0 [⟨4096, 64, true, 1⟩, ⟨8192, 64, true, 0⟩]⟩
  , ⟨"V051", "P2", "rust", "p2_rej_three_cycle", false,
      .virtioChain 4 0 [⟨4096, 64, true, 1⟩, ⟨8192, 64, true, 2⟩, ⟨12288, 64, true, 0⟩]⟩
  , ⟨"V052", "P2", "rust", "p2_rej_four_cycle_full_ring", false,
      .virtioChain 4 0 [⟨4096, 64, true, 1⟩, ⟨8192, 64, true, 2⟩, ⟨12288, 64, true, 3⟩, ⟨16384, 64, true, 0⟩]⟩
  , ⟨"V053", "P2", "rust", "p2_rej_lasso_tail_cycle", false,
      .virtioChain 4 0 [⟨4096, 64, true, 1⟩, ⟨8192, 64, true, 2⟩, ⟨12288, 64, true, 1⟩]⟩
  , ⟨"V054", "P2", "rust", "p2_rej_head_equals_qsize", false,
      .virtioChain 4 4 [⟨4096, 64, false, 0⟩]⟩
  , ⟨"V055", "P2", "rust", "p2_rej_head_gt_qsize", false,
      .virtioChain 4 15 [⟨4096, 64, false, 0⟩]⟩
  , ⟨"V056", "P2", "rust", "p2_rej_next_equals_qsize", false,
      .virtioChain 4 0 [⟨4096, 64, true, 4⟩]⟩
  , ⟨"V057", "P2", "rust", "p2_rej_next_far_oob", false,
      .virtioChain 4 0 [⟨4096, 64, true, 1⟩, ⟨8192, 64, true, 255⟩]⟩
  , ⟨"V058", "P2", "rust", "p2_rej_u32_byte_overflow_exact", false,
      .virtioChain 4 0 [⟨4096, 2147483648, true, 1⟩, ⟨8192, 2147483648, false, 0⟩]⟩
  , ⟨"V059", "P2", "rust", "p2_rej_u32_byte_overflow_max_plus_1", false,
      .virtioChain 4 0 [⟨4096, 4294967295, true, 1⟩, ⟨8192, 1, false, 0⟩]⟩
  , ⟨"V060", "P2", "rust", "p2_rej_u32_overflow_third_hop", false,
      .virtioChain 4 0 [⟨4096, 2000000000, true, 1⟩, ⟨8192, 2000000000, true, 2⟩, ⟨12288, 1000000000, false, 0⟩]⟩
  , ⟨"V061", "P2", "rust", "p2_rej_qsize_zero", false,
      .virtioChain 0 0 [⟨4096, 64, false, 0⟩]⟩
  , ⟨"V062", "P2", "rust", "p2_rej_qsize_2_two_cycle", false,
      .virtioChain 2 0 [⟨4096, 64, true, 1⟩, ⟨8192, 64, true, 0⟩]⟩
  , ⟨"V063", "P2", "rust", "p2_rej_qsize_8_self_loop_idx3", false,
      .virtioChain 8 3 [⟨4096, 64, false, 0⟩, ⟨8192, 64, false, 0⟩, ⟨12288, 64, false, 0⟩, ⟨16384, 64, true, 3⟩]⟩
  , ⟨"V064", "P2", "rust", "p2_rej_qsize_2_oob_hop", false,
      .virtioChain 2 0 [⟨4096, 64, true, 1⟩, ⟨8192, 64, true, 2⟩]⟩ ]

/-- Pillar 3 (`virtio-queue` indirect non-nesting & `u16` wrap): 32 vectors (16 accept + 16 reject). -/
def p3Vectors : List FcGoldenRow :=
  [ ⟨"V065", "P3", "rust", "p3_direct_avail_zero", true, .indirectWrap 16 0 0 0 false false⟩
  , ⟨"V066", "P3", "rust", "p3_direct_avail_half", true, .indirectWrap 16 8 0 0 false false⟩
  , ⟨"V067", "P3", "rust", "p3_direct_avail_full", true, .indirectWrap 16 16 0 0 false false⟩
  , ⟨"V068", "P3", "rust", "p3_direct_wrap_65535_to_0", true, .indirectWrap 16 0 65535 0 false false⟩
  , ⟨"V069", "P3", "rust", "p3_direct_wrap_65535_to_3", true, .indirectWrap 16 3 65535 0 false false⟩
  , ⟨"V070", "P3", "rust", "p3_direct_wrap_65520_to_0", true, .indirectWrap 16 0 65520 0 false false⟩
  , ⟨"V071", "P3", "rust", "p3_direct_wrap_exact_qsize", true, .indirectWrap 8 5 65533 0 false false⟩
  , ⟨"V072", "P3", "rust", "p3_direct_qsize_256_wrap", true, .indirectWrap 256 128 65408 0 false false⟩
  , ⟨"V073", "P3", "rust", "p3_indirect_1_entry_16b", true, .indirectWrap 16 1 0 16 true false⟩
  , ⟨"V074", "P3", "rust", "p3_indirect_4_entries_64b", true, .indirectWrap 16 4 0 64 true false⟩
  , ⟨"V075", "P3", "rust", "p3_indirect_16_entries_256b", true, .indirectWrap 16 8 0 256 true false⟩
  , ⟨"V076", "P3", "rust", "p3_indirect_wrap_65535_to_2", true, .indirectWrap 16 2 65535 64 true false⟩
  , ⟨"V077", "P3", "rust", "p3_indirect_wrap_65530_to_6", true, .indirectWrap 16 6 65530 128 true false⟩
  , ⟨"V078", "P3", "rust", "p3_indirect_64_entries_1024b", true, .indirectWrap 32 10 0 1024 true false⟩
  , ⟨"V079", "P3", "rust", "p3_indirect_256_entries_4096b", true, .indirectWrap 64 1 65535 4096 true false⟩
  , ⟨"V080", "P3", "rust", "p3_indirect_2_entries_32b", true, .indirectWrap 4 0 65532 32 true false⟩
  , ⟨"V081", "P3", "rust", "p3_rej_nested_indirect_m3_witness", false, .indirectWrap 16 1 0 32 true true⟩
  , ⟨"V082", "P3", "rust", "p3_rej_nested_indirect_16b", false, .indirectWrap 16 1 0 16 true true⟩
  , ⟨"V083", "P3", "rust", "p3_rej_nested_indirect_on_wrap", false, .indirectWrap 16 3 65535 64 true true⟩
  , ⟨"V084", "P3", "rust", "p3_rej_indirect_len_zero", false, .indirectWrap 16 1 0 0 true false⟩
  , ⟨"V085", "P3", "rust", "p3_rej_indirect_unaligned_1", false, .indirectWrap 16 1 0 1 true false⟩
  , ⟨"V086", "P3", "rust", "p3_rej_indirect_unaligned_15", false, .indirectWrap 16 1 0 15 true false⟩
  , ⟨"V087", "P3", "rust", "p3_rej_indirect_unaligned_24", false, .indirectWrap 16 1 0 24 true false⟩
  , ⟨"V088", "P3", "rust", "p3_rej_indirect_unaligned_33", false, .indirectWrap 16 1 0 33 true false⟩
  , ⟨"V089", "P3", "rust", "p3_rej_indirect_entries_gt_u16max", false, .indirectWrap 16 1 0 1048576 true false⟩
  , ⟨"V090", "P3", "rust", "p3_rej_indirect_entries_huge", false, .indirectWrap 16 1 0 2097152 true false⟩
  , ⟨"V091", "P3", "rust", "p3_rej_avail_pending_gt_qsize", false, .indirectWrap 16 17 0 0 false false⟩
  , ⟨"V092", "P3", "rust", "p3_rej_avail_wrap_overflow_by_1", false, .indirectWrap 16 16 65535 0 false false⟩
  , ⟨"V093", "P3", "rust", "p3_rej_avail_wrap_backward", false, .indirectWrap 16 0 1 0 false false⟩
  , ⟨"V094", "P3", "rust", "p3_rej_avail_wrap_qsize8_9", false, .indirectWrap 8 6 65533 0 false false⟩
  , ⟨"V095", "P3", "rust", "p3_rej_qsize_zero", false, .indirectWrap 0 0 0 0 false false⟩
  , ⟨"V096", "P3", "rust", "p3_rej_qsize_gt_max", false, .indirectWrap 32769 1 0 0 false false⟩ ]

/-- Pillar 4 (`seccomp-BPF` C11 WSL2 16 vectors + Firecracker `TokenBucket` Rust 16 vectors = 32 vectors). -/
def p4Vectors : List FcGoldenRow :=
  [ ⟨"V097", "P4", "c11", "p4_seccomp_allow_read", true, .seccompBpf AUDIT_ARCH_X86_64 AUDIT_ARCH_X86_64 0⟩
  , ⟨"V098", "P4", "c11", "p4_seccomp_allow_write", true, .seccompBpf AUDIT_ARCH_X86_64 AUDIT_ARCH_X86_64 1⟩
  , ⟨"V099", "P4", "c11", "p4_seccomp_allow_close", true, .seccompBpf AUDIT_ARCH_X86_64 AUDIT_ARCH_X86_64 3⟩
  , ⟨"V100", "P4", "c11", "p4_seccomp_allow_fstat", true, .seccompBpf AUDIT_ARCH_X86_64 AUDIT_ARCH_X86_64 5⟩
  , ⟨"V101", "P4", "c11", "p4_seccomp_allow_mmap", true, .seccompBpf AUDIT_ARCH_X86_64 AUDIT_ARCH_X86_64 9⟩
  , ⟨"V102", "P4", "c11", "p4_seccomp_allow_ioctl", true, .seccompBpf AUDIT_ARCH_X86_64 AUDIT_ARCH_X86_64 16⟩
  , ⟨"V103", "P4", "c11", "p4_seccomp_allow_futex", true, .seccompBpf AUDIT_ARCH_X86_64 AUDIT_ARCH_X86_64 202⟩
  , ⟨"V104", "P4", "c11", "p4_seccomp_allow_exit_group", true, .seccompBpf AUDIT_ARCH_X86_64 AUDIT_ARCH_X86_64 231⟩
  , ⟨"V105", "P4", "c11", "p4_seccomp_kill_wrong_arch_i386", false, .seccompBpf 1073741827 AUDIT_ARCH_X86_64 0⟩
  , ⟨"V106", "P4", "c11", "p4_seccomp_kill_wrong_arch_aarch64", false, .seccompBpf AUDIT_ARCH_AARCH64 AUDIT_ARCH_X86_64 1⟩
  , ⟨"V107", "P4", "c11", "p4_seccomp_kill_wrong_arch_zero", false, .seccompBpf 0 AUDIT_ARCH_X86_64 231⟩
  , ⟨"V108", "P4", "c11", "p4_seccomp_kill_unlisted_execve", false, .seccompBpf AUDIT_ARCH_X86_64 AUDIT_ARCH_X86_64 59⟩
  , ⟨"V109", "P4", "c11", "p4_seccomp_kill_unlisted_ptrace", false, .seccompBpf AUDIT_ARCH_X86_64 AUDIT_ARCH_X86_64 101⟩
  , ⟨"V110", "P4", "c11", "p4_seccomp_kill_unlisted_clone", false, .seccompBpf AUDIT_ARCH_X86_64 AUDIT_ARCH_X86_64 56⟩
  , ⟨"V111", "P4", "c11", "p4_seccomp_kill_unlisted_bpf", false, .seccompBpf AUDIT_ARCH_X86_64 AUDIT_ARCH_X86_64 321⟩
  , ⟨"V112", "P4", "c11", "p4_seccomp_kill_unlisted_mount", false, .seccompBpf AUDIT_ARCH_X86_64 AUDIT_ARCH_X86_64 165⟩
  , ⟨"V113", "P4", "rust", "p4_tb_basic_consume", true, .tokenBucket 1000 0 1000 400 0 0⟩
  , ⟨"V114", "P4", "rust", "p4_tb_exact_drain", true, .tokenBucket 1000 0 1000 1000 0 0⟩
  , ⟨"V115", "P4", "rust", "p4_tb_burst_consume", true, .tokenBucket 1000 500 1000 300 0 0⟩
  , ⟨"V116", "P4", "rust", "p4_tb_burst_plus_budget", true, .tokenBucket 1000 500 1000 800 0 0⟩
  , ⟨"V117", "P4", "rust", "p4_tb_force_clamp_budget_m4", true, .tokenBucket 1000 0 1000 200 0 900⟩
  , ⟨"V118", "P4", "rust", "p4_tb_force_clamp_burst", true, .tokenBucket 1000 500 1000 100 0 5000⟩
  , ⟨"V119", "P4", "rust", "p4_tb_force_huge_clamp", true, .tokenBucket 500 0 100 250 0 100000⟩
  , ⟨"V120", "P4", "rust", "p4_tb_zero_reduce_full_clamp", true, .tokenBucket 1000 0 1000 0 0 500⟩
  , ⟨"V121", "P4", "rust", "p4_tb_rej_zero_size", false, .tokenBucket 0 100 1000 10 0 0⟩
  , ⟨"V122", "P4", "rust", "p4_tb_rej_zero_refill_ms", false, .tokenBucket 1000 100 0 10 0 0⟩
  , ⟨"V123", "P4", "rust", "p4_tb_rej_both_zero", false, .tokenBucket 0 0 0 0 0 0⟩
  , ⟨"V124", "P4", "rust", "p4_tb_rej_overconsumption", false, .tokenBucket 1000 0 1000 1500 0 0⟩
  , ⟨"V125", "P4", "rust", "p4_tb_rej_overconsumption_after_burst", false, .tokenBucket 1000 200 1000 1500 0 0⟩
  , ⟨"V126", "P4", "rust", "p4_tb_rej_overconsumption_then_clamp", false, .tokenBucket 1000 0 1000 2000 0 5000⟩
  , ⟨"V127", "P4", "rust", "p4_tb_rej_overconsumption_small_bucket", false, .tokenBucket 64 16 100 100 0 500⟩
  , ⟨"V128", "P4", "rust", "p4_tb_rej_zero_size_large_burst", false, .tokenBucket 0 9999 500 1 0 0⟩ ]

/-- Complete 128-vector suite (`32` per pillar; `64` accept + `64` reject). -/
def allGoldenVectors : List FcGoldenRow :=
  p1Vectors ++ p2Vectors ++ p3Vectors ++ p4Vectors

private theorem length_append_eq {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length :=
  List.length_append

private theorem allFcParityOk_append :
    ∀ (xs ys : List FcGoldenRow),
      allFcParityOk xs = true → allFcParityOk ys = true → allFcParityOk (xs ++ ys) = true
  | [], _, _, hy => hy
  | r :: rs, ys, hx, hy => by
    unfold allFcParityOk at hx
    show (rowParityOk r && allFcParityOk (rs ++ ys)) = true
    cases hr : rowParityOk r with
    | false => rw [hr] at hx; cases hx
    | true =>
      rw [hr] at hx
      exact allFcParityOk_append rs ys hx hy

private theorem countFcAccept_append :
    ∀ (xs ys : List FcGoldenRow),
      countFcAccept (xs ++ ys) = countFcAccept xs + countFcAccept ys
  | [], ys => by
    show countFcAccept ys = 0 + countFcAccept ys
    rw [Nat.zero_add]
  | r :: rs, ys => by
    show (if r.expectedAccept then 1 else 0) + countFcAccept (rs ++ ys) =
         ((if r.expectedAccept then 1 else 0) + countFcAccept rs) + countFcAccept ys
    rw [countFcAccept_append rs ys, Nat.add_assoc]

private theorem p1Vectors_len : p1Vectors.length = 32 := rfl
private theorem p2Vectors_len : p2Vectors.length = 32 := rfl
private theorem p3Vectors_len : p3Vectors.length = 32 := rfl
private theorem p4Vectors_len : p4Vectors.length = 32 := rfl

private theorem p1Vectors_parity : allFcParityOk p1Vectors = true := by decide
private theorem p2Vectors_parity : allFcParityOk p2Vectors = true := by decide
private theorem p3Vectors_parity : allFcParityOk p3Vectors = true := by decide
private theorem p4Vectors_parity : allFcParityOk p4Vectors = true := by decide

private theorem p1Vectors_accept : countFcAccept p1Vectors = 16 := rfl
private theorem p2Vectors_accept : countFcAccept p2Vectors = 16 := rfl
private theorem p3Vectors_accept : countFcAccept p3Vectors = 16 := rfl
private theorem p4Vectors_accept : countFcAccept p4Vectors = 16 := rfl

/-- Certified total vector count (`128` vectors across all 4 pillars). -/
theorem allGoldenVectors_length : allGoldenVectors.length = 128 := by
  unfold allGoldenVectors
  rw [length_append_eq, length_append_eq, length_append_eq,
      p1Vectors_len, p2Vectors_len, p3Vectors_len, p4Vectors_len]

/-- Certified exact accept vector count (`64` accept + `64` reject). -/
theorem allGoldenVectors_accept_count : countFcAccept allGoldenVectors = 64 := by
  unfold allGoldenVectors
  rw [countFcAccept_append, countFcAccept_append, countFcAccept_append,
      p1Vectors_accept, p2Vectors_accept, p3Vectors_accept, p4Vectors_accept]

/-- Certified Lean self-parity across all 128 golden vectors (`evalVectorAccept = expectedAccept`). -/
theorem allGoldenVectors_parity_certified : allFcParityOk allGoldenVectors = true :=
  allFcParityOk_append _ _
    (allFcParityOk_append _ _
      (allFcParityOk_append _ _ p1Vectors_parity p2Vectors_parity)
      p3Vectors_parity)
    p4Vectors_parity

/-! ### Deterministic JSON Emitter Using `ConstellationCore.WireJson` -/

private def renderSplitDesc (d : SplitDesc) : String :=
  jObj [
    jField "buf_addr" (toString d.bufAddr),
    jField "buf_len" (toString d.bufLen),
    jField "has_next" (jBool d.hasNext),
    jField "next_idx" (toString d.nextIdx)
  ]

private def renderPayloadJson : VectorPayload → String
  | .guestMem rb rl a l =>
    jObj [
      jField "kind" (jStr "guest_mem"),
      jField "region_base" (toString rb),
      jField "region_len" (toString rl),
      jField "addr" (toString a),
      jField "len" (toString l)
    ]
  | .virtioChain qs hi descs =>
    jObj [
      jField "kind" (jStr "virtio_chain"),
      jField "queue_size" (toString qs),
      jField "head_idx" (toString hi),
      jField "descs" ("[" ++ String.intercalate ", " (descs.map renderSplitDesc) ++ "]")
    ]
  | .indirectWrap qs av na ilen isInd nest =>
    jObj [
      jField "kind" (jStr "indirect_wrap"),
      jField "queue_size" (toString qs),
      jField "avail_idx" (toString av),
      jField "next_avail" (toString na),
      jField "indirect_len" (toString ilen),
      jField "is_indirect" (jBool isInd),
      jField "nested_indirect" (jBool nest)
    ]
  | .seccompBpf arch expArch nr =>
    jObj [
      jField "kind" (jStr "seccomp_bpf"),
      jField "arch" (toString arch),
      jField "expected_arch" (toString expArch),
      jField "syscall_nr" (toString nr)
    ]
  | .tokenBucket sz ib rt red elap fadd =>
    jObj [
      jField "kind" (jStr "token_bucket"),
      jField "bucket_size" (toString sz),
      jField "initial_burst" (toString ib),
      jField "refill_time_ms" (toString rt),
      jField "reduce_tokens" (toString red),
      jField "elapsed_ns" (toString elap),
      jField "force_add" (toString fadd)
    ]

/-- Convert a project row into a `ConstellationCore.WireJson.Golden.GoldenVector`. -/
def toCanonGoldenVector (r : FcGoldenRow) : GoldenVector :=
  mkRow r.id r.label (evalVectorAccept r.payload) (renderPayloadJson r.payload)

private def renderFcRowJson (r : FcGoldenRow) : String :=
  let leanAcc := evalVectorAccept r.payload
  let (o1, o2) := evalVectorOutputs r.payload
  let canon := toCanonGoldenVector r
  jObj [
    jField "id" (jStr canon.id),
    jField "pillar" (jStr r.pillar),
    jField "engine" (jStr r.engine),
    jField "label" (jStr canon.label),
    jField "expected_accept" (jBool r.expectedAccept),
    jField "lean_accept" (jBool leanAcc),
    jField "out1" (toString o1),
    jField "out2" (toString o2),
    jField "params" canon.payload
  ]

/-- Render the full deterministic `golden_vectors.json` document terminated by a single LF. -/
def renderGoldenFileJson (rows : List FcGoldenRow) : String :=
  let total := rows.length
  let acc := countFcAccept rows
  let rej := total - acc
  let body := "[\n  " ++ String.intercalate ",\n  " (rows.map renderFcRowJson) ++ "\n]"
  "{\n" ++
  "  \"schema_version\": \"firecracker-codecert-golden-v1\",\n" ++
  "  \"total_vectors\": " ++ toString total ++ ",\n" ++
  "  \"accept_vectors\": " ++ toString acc ++ ",\n" ++
  "  \"reject_vectors\": " ++ toString rej ++ ",\n" ++
  "  \"rust_vectors\": 112,\n" ++
  "  \"c11_vectors\": 16,\n" ++
  "  \"seccomp_allowlist\": [0, 1, 3, 5, 8, 9, 11, 12, 16, 19, 20, 60, 202, 231],\n" ++
  "  \"vectors\": " ++ body ++ "\n" ++
  "}\n"

end FirecrackerCodeCert.Spec
