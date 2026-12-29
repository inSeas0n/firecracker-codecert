import Vendor.ConstellationCoreSingle
import FirecrackerCodeCert.Spec.Types
import FirecrackerCodeCert.Spec.SecuritySpec
import FirecrackerCodeCert.Spec.SeccompRateLimiter

/-!
# Pillar 4 Proofs: Firecracker Seccomp-BPF Fail-Closed Kill & `TokenBucket` Conservation

Proves exact equivalence between classic-BPF bytecode execution (`execSeccompBpf` over
`compileSeccompFilter`) and the declarative allowlist policy, plus universal `TokenBucket`
capacity/burst conservation (`0 <= budget <= size`, `0 <= burst <= initialBurst`) and
`ConstellationCore.OSKernel` capability confinement.

Zero `def`/`structure`/`inductive` declarations (100% Palomar Kernel #6 clean).
Strictly `<= {propext}` (`0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`).
-/

namespace FirecrackerCodeCert.Proofs.SeccompRateLimiter

open ConstellationCore.OSKernel
open FirecrackerCodeCert.Spec

private theorem lookupBpf_append_shift :
    ∀ (pfx suf : List BpfOp) (pc : Nat),
      lookupBpf (pfx ++ suf) (pfx.length + pc) = lookupBpf suf pc
  | [], suf, pc => by
    show lookupBpf suf (0 + pc) = lookupBpf suf pc
    rw [Nat.zero_add]
  | _ :: ps, suf, pc => by
    show lookupBpf (_ :: (ps ++ suf)) (ps.length + 1 + pc) = lookupBpf suf pc
    rw [Nat.add_right_comm ps.length 1 pc]
    exact lookupBpf_append_shift ps suf pc

private theorem execBpfAux_append_shift (pfx suf : List BpfOp) (inp : SeccompInput) :
    ∀ (fuel pc acc : Nat),
      execBpfAux (pfx ++ suf) inp fuel (pfx.length + pc) acc =
      execBpfAux suf inp fuel pc acc
  | 0, _, _ => rfl
  | fuel + 1, pc, acc => by
    unfold execBpfAux
    rw [lookupBpf_append_shift pfx suf pc]
    cases lookupBpf suf pc with
    | none => rfl
    | some ins =>
      dsimp only
      cases ins with
      | ldArch =>
        dsimp only
        rw [Nat.add_assoc pfx.length pc 1]
        exact execBpfAux_append_shift pfx suf inp fuel (pc + 1) inp.arch
      | ldNr =>
        dsimp only
        rw [Nat.add_assoc pfx.length pc 1]
        exact execBpfAux_append_shift pfx suf inp fuel (pc + 1) inp.syscallNr
      | jeqK imm jt jf =>
        dsimp only
        cases decide (acc = imm) with
        | true =>
          dsimp only
          rw [Nat.add_assoc pfx.length pc 1, Nat.add_assoc pfx.length (pc + 1) jt]
          exact execBpfAux_append_shift pfx suf inp fuel (pc + 1 + jt) acc
        | false =>
          dsimp only
          rw [Nat.add_assoc pfx.length pc 1, Nat.add_assoc pfx.length (pc + 1) jf]
          exact execBpfAux_append_shift pfx suf inp fuel (pc + 1 + jf) acc
      | retK _ => rfl

private theorem compileSyscallChecks_len :
    ∀ (allowlist : List Nat),
      (compileSyscallChecks allowlist).length = 2 * allowlist.length + 1
  | [] => rfl
  | _ :: xs => by
    show (compileSyscallChecks xs).length + 2 = 2 * (xs.length + 1) + 1
    rw [compileSyscallChecks_len xs, Nat.mul_add, Nat.add_right_comm (2 * xs.length) 1 2]

private theorem execBpfAux_syscallChecks (inp : SeccompInput) :
    ∀ (allowlist : List Nat) (fuel : Nat),
      (compileSyscallChecks allowlist).length ≤ fuel →
      execBpfAux (compileSyscallChecks allowlist) inp fuel 0 inp.syscallNr =
        cond (syscallInList inp.syscallNr allowlist) SECCOMP_RET_ALLOW SECCOMP_RET_KILL_PROCESS
  | [], 0, hlen => False.elim (Nat.not_succ_le_zero 0 hlen)
  | [], _ + 1, _ => rfl
  | x :: xs, 0, hlen => False.elim (Nat.not_succ_le_zero _ hlen)
  | x :: xs, fuel + 1, hlen => by
    unfold compileSyscallChecks
    unfold execBpfAux
    dsimp only [lookupBpf]
    cases heq : decide (inp.syscallNr = x) with
    | true =>
      dsimp only
      have hxe : x = inp.syscallNr := (of_decide_eq_true heq).symm
      have hmem : syscallInList inp.syscallNr (x :: xs) = true := by
        unfold syscallInList
        rw [decide_eq_true hxe]
      rw [hmem]
      cases fuel with
      | zero =>
        have h3 : 3 ≤ 1 := Nat.le_trans (by
          show 3 ≤ (compileSyscallChecks xs).length + 2
          rw [compileSyscallChecks_len xs]
          exact Nat.add_le_add_right (Nat.succ_le_succ (Nat.zero_le _)) 2) hlen
        exact False.elim (Nat.not_le_of_lt (by decide : 1 < 3) h3)
      | succ _ =>
        rfl
    | false =>
      dsimp only
      have hne : x ≠ inp.syscallNr := fun h => of_decide_eq_false heq h.symm
      have hmem : syscallInList inp.syscallNr (x :: xs) = syscallInList inp.syscallNr xs := by
        show (match decide (x = inp.syscallNr) with
              | true => true
              | false => syscallInList inp.syscallNr xs) = syscallInList inp.syscallNr xs
        rw [decide_eq_false hne]
      rw [hmem]
      have hshift := execBpfAux_append_shift
        [BpfOp.jeqK x 0 1, BpfOp.retK SECCOMP_RET_ALLOW]
        (compileSyscallChecks xs) inp fuel 0 inp.syscallNr
      dsimp only [List.length] at hshift
      have hlen' : (compileSyscallChecks xs).length ≤ fuel := by
        have hlen2 : (compileSyscallChecks xs).length + 2 ≤ fuel + 1 := hlen
        exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_succ _) hlen2)
      show execBpfAux
             ([BpfOp.jeqK x 0 1, BpfOp.retK SECCOMP_RET_ALLOW] ++ compileSyscallChecks xs)
             inp fuel 2 inp.syscallNr = _
      rw [hshift]
      exact execBpfAux_syscallChecks inp xs fuel hlen'

/-- **Exact Classic-BPF Bytecode Soundness**: `evalCompiledSeccomp` executes the compiled
    `[ldArch, jeqK expectedArch 1 0, retK KILL, ldNr, ...]` program and matches the
    declarative fail-closed Firecracker policy identically for every `arch`, `syscallNr`, and `allowlist`. -/
theorem evalCompiledSeccomp_exact (expectedArch : Nat) (allowlist : List Nat) (inp : SeccompInput) :
    evalCompiledSeccomp expectedArch allowlist inp =
      cond (decide (inp.arch = expectedArch) && syscallInList inp.syscallNr allowlist)
        SECCOMP_RET_ALLOW SECCOMP_RET_KILL_PROCESS := by
  unfold evalCompiledSeccomp execSeccompBpf compileSeccompFilter
  have hlen : ([BpfOp.ldArch, BpfOp.jeqK expectedArch 1 0, BpfOp.retK SECCOMP_RET_KILL_PROCESS, BpfOp.ldNr] ++
               compileSyscallChecks allowlist).length =
              (compileSyscallChecks allowlist).length + 4 := by
    rw [List.length_append, Nat.add_comm]
    rfl
  rw [hlen]
  cases harch : decide (inp.arch = expectedArch) with
  | false =>
    dsimp only [List.cons_append, List.nil_append]
    unfold execBpfAux
    dsimp only [lookupBpf]
    unfold execBpfAux
    dsimp only [lookupBpf]
    rw [harch]
    rfl
  | true =>
    dsimp only [List.cons_append, List.nil_append]
    unfold execBpfAux
    dsimp only [lookupBpf]
    unfold execBpfAux
    dsimp only [lookupBpf]
    rw [harch]
    dsimp only
    unfold execBpfAux
    dsimp only [lookupBpf]
    have hsh := execBpfAux_append_shift
      [BpfOp.ldArch, BpfOp.jeqK expectedArch 1 0, BpfOp.retK SECCOMP_RET_KILL_PROCESS, BpfOp.ldNr]
      (compileSyscallChecks allowlist) inp ((compileSyscallChecks allowlist).length + 2) 0 inp.syscallNr
    dsimp only [List.length, List.cons_append, List.nil_append] at hsh
    rw [hsh]
    exact execBpfAux_syscallChecks inp allowlist ((compileSyscallChecks allowlist).length + 2)
      (Nat.le_add_right _ 2)

/-- Wrong `AUDIT_ARCH` ALWAYS triggers `SECCOMP_RET_KILL_PROCESS`, even for allowlisted syscalls. -/
theorem evalCompiledSeccomp_wrong_arch_kills
    (expectedArch : Nat) (allowlist : List Nat) (inp : SeccompInput)
    (hne : inp.arch ≠ expectedArch) :
    evalCompiledSeccomp expectedArch allowlist inp = SECCOMP_RET_KILL_PROCESS := by
  rw [evalCompiledSeccomp_exact, decide_eq_false hne]
  rfl

/-- Unlisted syscall ALWAYS triggers `SECCOMP_RET_KILL_PROCESS`, even on the right architecture. -/
theorem evalCompiledSeccomp_unlisted_kills
    (expectedArch : Nat) (allowlist : List Nat) (inp : SeccompInput)
    (hnot : syscallInList inp.syscallNr allowlist = false) :
    evalCompiledSeccomp expectedArch allowlist inp = SECCOMP_RET_KILL_PROCESS := by
  rw [evalCompiledSeccomp_exact, hnot]
  cases decide (inp.arch = expectedArch) <;> rfl

/-- `ConstellationCore.CoopProof.natMin a b <= b` for all `a b`. -/
theorem tokenBucketClamp_le_cap (a b : Nat) : ConstellationCore.CoopProof.natMin a b ≤ b := by
  unfold ConstellationCore.CoopProof.natMin
  cases h : Nat.ble a b with
  | true => exact Nat.le_of_ble_eq_true h
  | false => exact Nat.le_refl b

/-- `tokenBucketAutoReplenish` universally preserves `budget <= size` and `burst` invariant. -/
theorem tokenBucketAutoReplenish_bounded (tb : TokenBucketModel) (elapsedNs : Nat) :
    (tokenBucketAutoReplenish tb elapsedNs).size = tb.size ∧
    (tokenBucketAutoReplenish tb elapsedNs).initialBurst = tb.initialBurst ∧
    (tokenBucketAutoReplenish tb elapsedNs).budget ≤ tb.size ∧
    (tokenBucketAutoReplenish tb elapsedNs).burst = tb.burst := by
  unfold tokenBucketAutoReplenish
  cases decide (1000000 * tb.refillTimeMs ≤ elapsedNs) with
  | true => exact ⟨rfl, rfl, Nat.le_refl tb.size, rfl⟩
  | false => exact ⟨rfl, rfl, tokenBucketClamp_le_cap _ tb.size, rfl⟩

/-- `tokenBucketForceReplenish` universally preserves `budget <= size` and `burst <= initialBurst`. -/
theorem tokenBucketForceReplenish_bounded (tb : TokenBucketModel) (tokens : Nat)
    (hb : tb.budget ≤ tb.size) (hbu : tb.burst ≤ tb.initialBurst) :
    (tokenBucketForceReplenish tb tokens).size = tb.size ∧
    (tokenBucketForceReplenish tb tokens).initialBurst = tb.initialBurst ∧
    (tokenBucketForceReplenish tb tokens).budget ≤ tb.size ∧
    (tokenBucketForceReplenish tb tokens).burst ≤ tb.initialBurst := by
  unfold tokenBucketForceReplenish
  cases decide (0 < tb.burst) with
  | true => exact ⟨rfl, rfl, hb, tokenBucketClamp_le_cap _ tb.initialBurst⟩
  | false => exact ⟨rfl, rfl, tokenBucketClamp_le_cap _ tb.size, hbu⟩

private theorem tokenBucketConsumeAfterReplenish_bounded (tb : TokenBucketModel) (tokens : Nat)
    (hb : tb.budget ≤ tb.size) (hbu : tb.burst ≤ tb.initialBurst) :
    let tb' := (tokenBucketConsumeAfterReplenish tb tokens).2
    tb'.size = tb.size ∧ tb'.initialBurst = tb.initialBurst ∧
    tb'.budget ≤ tb.size ∧ tb'.burst ≤ tb.initialBurst := by
  unfold tokenBucketConsumeAfterReplenish
  cases decide (tb.size < tokens) with
  | true => exact ⟨rfl, rfl, Nat.zero_le _, hbu⟩
  | false =>
    cases decide (tb.budget < tokens) with
    | true => exact ⟨rfl, rfl, hb, hbu⟩
    | false => exact ⟨rfl, rfl, Nat.le_trans (Nat.sub_le tb.budget tokens) hb, hbu⟩

/-- `tokenBucketReduce` universally preserves `budget <= size` and `burst <= initialBurst`. -/
theorem tokenBucketReduce_bounded (tb : TokenBucketModel) (tokens elapsedNs : Nat)
    (hb : tb.budget ≤ tb.size) (hbu : tb.burst ≤ tb.initialBurst) :
    let tb' := (tokenBucketReduce tb tokens elapsedNs).2
    tb'.size = tb.size ∧ tb'.initialBurst = tb.initialBurst ∧
    tb'.budget ≤ tb.size ∧ tb'.burst ≤ tb.initialBurst := by
  unfold tokenBucketReduce
  cases decide (0 < tb.burst) with
  | true =>
    cases decide (tokens ≤ tb.burst) with
    | true =>
      exact ⟨rfl, rfl, hb, Nat.le_trans (Nat.sub_le tb.burst tokens) hbu⟩
    | false =>
      cases decide (tokens - tb.burst ≤ tb.budget) with
      | true =>
        exact ⟨rfl, rfl, Nat.le_trans (Nat.sub_le tb.budget _) hb, Nat.zero_le _⟩
      | false =>
        have hr := tokenBucketAutoReplenish_bounded { tb with burst := 0 } elapsedNs
        have hb1 : (tokenBucketAutoReplenish { tb with burst := 0 } elapsedNs).budget ≤
            (tokenBucketAutoReplenish { tb with burst := 0 } elapsedNs).size := by
          rw [hr.1]; exact hr.2.2.1
        have hbu1 : (tokenBucketAutoReplenish { tb with burst := 0 } elapsedNs).burst ≤
            (tokenBucketAutoReplenish { tb with burst := 0 } elapsedNs).initialBurst := by
          rw [hr.2.1, hr.2.2.2]; exact Nat.zero_le _
        have hc := tokenBucketConsumeAfterReplenish_bounded
          (tokenBucketAutoReplenish { tb with burst := 0 } elapsedNs) (tokens - tb.burst) hb1 hbu1
        dsimp only
        exact ⟨Eq.trans hc.1 hr.1, Eq.trans hc.2.1 hr.2.1,
               Nat.le_trans hc.2.2.1 (Nat.le_of_eq hr.1),
               Nat.le_trans hc.2.2.2 (Nat.le_of_eq hr.2.1)⟩
  | false =>
    dsimp only
    cases decide (tokens ≤ tb.budget) with
    | true =>
      exact ⟨rfl, rfl, Nat.le_trans (Nat.sub_le tb.budget tokens) hb, hbu⟩
    | false =>
      have hr := tokenBucketAutoReplenish_bounded tb elapsedNs
      have hb1 : (tokenBucketAutoReplenish tb elapsedNs).budget ≤
          (tokenBucketAutoReplenish tb elapsedNs).size := by
        rw [hr.1]; exact hr.2.2.1
      have hbu1 : (tokenBucketAutoReplenish tb elapsedNs).burst ≤
          (tokenBucketAutoReplenish tb elapsedNs).initialBurst := by
        rw [hr.2.1, hr.2.2.2]; exact hbu
      have hc := tokenBucketConsumeAfterReplenish_bounded
        (tokenBucketAutoReplenish tb elapsedNs) tokens hb1 hbu1
      dsimp only
      exact ⟨Eq.trans hc.1 hr.1, Eq.trans hc.2.1 hr.2.1,
             Nat.le_trans hc.2.2.1 (Nat.le_of_eq hr.1),
             Nat.le_trans hc.2.2.2 (Nat.le_of_eq hr.2.1)⟩

/-- **P4 Headline Theorem**: `evalSeccompRate` universally satisfies Tier-1
    `SeccompBpfDefaultKillAndTokenConservation`. -/
theorem evalSeccompRate_safe (req : SeccompRateReq) :
    SeccompBpfDefaultKillAndTokenConservation req.arch req.expectedArch req.syscallNr
      (syscallInList req.syscallNr req.allowlist)
      req.bucketSize req.initialBurst req.refillTimeMs (evalSeccompRate req) := by
  refine ⟨?_, ?_, ?_⟩
  · intro o ho
    unfold evalSeccompRate tokenBucketNew at ho
    cases h1 : decide (0 < req.bucketSize) with
    | false => rw [h1] at ho; cases ho
    | true =>
      rw [h1] at ho; dsimp only at ho
      cases h2 : decide (0 < req.refillTimeMs) with
      | false => rw [h2] at ho; cases ho
      | true =>
        rw [h2] at ho; dsimp only at ho
        cases ho
        have htb0Size : 0 < req.bucketSize := of_decide_eq_true h1
        let tb0 : TokenBucketModel :=
          ⟨req.bucketSize, req.initialBurst, req.refillTimeMs, req.bucketSize, req.initialBurst⟩
        have hr1 := tokenBucketReduce_bounded tb0 req.reduceTokens req.elapsedNs
          (Nat.le_refl _) (Nat.le_refl _)
        let tb1 := (tokenBucketReduce tb0 req.reduceTokens req.elapsedNs).2
        have hb1 : tb1.budget ≤ tb1.size := by rw [hr1.1]; exact hr1.2.2.1
        have hbu1 : tb1.burst ≤ tb1.initialBurst := by rw [hr1.2.1]; exact hr1.2.2.2
        have hr2 := tokenBucketForceReplenish_bounded tb1 req.forceAdd hb1 hbu1
        have hsz : (tokenBucketForceReplenish tb1 req.forceAdd).size = req.bucketSize :=
          Eq.trans hr2.1 hr1.1
        have hib : (tokenBucketForceReplenish tb1 req.forceAdd).initialBurst = req.initialBurst :=
          Eq.trans hr2.2.1 hr1.2.1
        have hbud : (tokenBucketForceReplenish tb1 req.forceAdd).budget ≤
            (tokenBucketForceReplenish tb1 req.forceAdd).size := by
          rw [hr2.1]; exact hr2.2.2.1
        have hbur : (tokenBucketForceReplenish tb1 req.forceAdd).burst ≤
            (tokenBucketForceReplenish tb1 req.forceAdd).initialBurst := by
          rw [hr2.2.1]; exact hr2.2.2.2
        refine ⟨rfl, ?_, ?_, ?_, ?_, hsz, hib, hbud, hbur⟩
        · intro hne
          exact evalCompiledSeccomp_wrong_arch_kills req.expectedArch req.allowlist
            ⟨req.arch, req.syscallNr⟩ hne
        · intro ⟨_, hnot⟩
          exact evalCompiledSeccomp_unlisted_kills req.expectedArch req.allowlist
            ⟨req.arch, req.syscallNr⟩ hnot
        · intro ⟨heq, hin⟩
          rw [evalCompiledSeccomp_exact, decide_eq_true heq, hin]
          rfl
        · rw [hsz]; exact htb0Size
  · intro ⟨h1, h2⟩
    unfold evalSeccompRate tokenBucketNew
    rw [decide_eq_true h1]; dsimp only
    rw [decide_eq_true h2]; dsimp only
    exact ⟨_, rfl⟩
  · intro hbad
    unfold evalSeccompRate tokenBucketNew
    cases hbad with
    | inl hz =>
      have hf : decide (0 < req.bucketSize) = false := by rw [hz]; rfl
      rw [hf]
    | inr hz2 =>
      cases h1 : decide (0 < req.bucketSize) with
      | false => rfl
      | true =>
        dsimp only
        have hf : decide (0 < req.refillTimeMs) = false := by rw [hz2]; rfl
        rw [hf]

/-- Native `ConstellationCore.OSKernel` bridge: layering additional seccomp/Landlock
    restrictions over a Firecracker syscall rights mask is monotonically narrowing. -/
theorem seccomp_layer_restriction_monotone
    (allowlist table : List Nat) (layers : List RightsMask) (extra : RightsMask) :
    rightsSubset
      (effectiveRights (toSyscallRightsMask allowlist table) (layers ++ [extra]))
      (effectiveRights (toSyscallRightsMask allowlist table) layers) :=
  landlock_restrict_monotone (toSyscallRightsMask allowlist table) layers extra

end FirecrackerCodeCert.Proofs.SeccompRateLimiter
