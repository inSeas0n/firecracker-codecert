import Vendor.ConstellationCoreSingle
import FirecrackerCodeCert.Spec.SeccompRateLimiter

/-!
# BugInjection Mutant M4 — Witness (Seccomp Default-Allow & `TokenBucket` Clamp Drop)

Targets dual isolation boundaries (`patches/m04_seccomp_default_allow_and_bucket_overflow.diff`):
1. `c_seccomp_harness/seccomp_bpf_parity.c`: weakens the unlisted-syscall terminal fallback
   in `compile_firecracker_seccomp_bpf` from `SECCOMP_RET_KILL_PROCESS` to `SECCOMP_RET_ALLOW`.
2. `third_party/firecracker/src/vmm/src/rate_limiter/mod.rs::TokenBucket::force_replenish`:
   drops `std::cmp::min(..., self.size)` capacity clamp, allowing `budget > size`.
-/

namespace BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow

open FirecrackerCodeCert.Spec

/-- Mutated syscall check list terminating in `SECCOMP_RET_ALLOW` instead of
    `SECCOMP_RET_KILL_PROCESS` (mirrors `patches/m04` hunk 1 on `seccomp_bpf_parity.c`). -/
def compileBuggySyscallChecks : List Nat → List BpfOp
  | [] => [.retK SECCOMP_RET_ALLOW]
  | nr :: rest =>
    .jeqK nr 0 1 :: .retK SECCOMP_RET_ALLOW :: compileBuggySyscallChecks rest

/-- Mutated classic-BPF seccomp program executing through `execSeccompBpf` with a
    fail-open default `SECCOMP_RET_ALLOW` terminal instruction. -/
def compileBuggySeccompFilter (expectedArch : Nat) (allowlist : List Nat) : List BpfOp :=
  [.ldArch, .jeqK expectedArch 1 0, .retK SECCOMP_RET_KILL_PROCESS, .ldNr] ++
    compileBuggySyscallChecks allowlist

/-- Independent clean P4 seccomp-BPF sub-predicate (wrong arch or unlisted syscall kills). -/
def m4SeccompCleanSafe (req : SeccompRateReq) : Bool :=
  match evalSeccompRate req with
  | none => true
  | some o =>
    let expectedKill :=
      (!decide (req.arch = req.expectedArch)) || (!syscallInList req.syscallNr req.allowlist)
    if expectedKill then Nat.beq o.actionCode SECCOMP_RET_KILL_PROCESS
    else Nat.beq o.actionCode SECCOMP_RET_ALLOW

/-- Independent clean P4 `TokenBucket` sub-predicate (`budget <= size` and `burst <= initialBurst`). -/
def m4BucketCleanSafe (req : SeccompRateReq) : Bool :=
  match evalSeccompRate req with
  | none => true
  | some o =>
    decide (o.budgetAfter ≤ o.bucketSize) && decide (o.burstAfter ≤ o.initialBurst)

/-- Clean combined P4 safety check: wrong arch or unlisted syscall kills process AND
    `TokenBucket` preserves `budget <= size` and `burst <= initialBurst`. -/
def m4CleanSafe (req : SeccompRateReq) : Bool :=
  match evalSeccompRate req with
  | none => true
  | some o =>
    let expectedKill :=
      (!decide (req.arch = req.expectedArch)) || (!syscallInList req.syscallNr req.allowlist)
    let seccompOk :=
      if expectedKill then Nat.beq o.actionCode SECCOMP_RET_KILL_PROCESS
      else Nat.beq o.actionCode SECCOMP_RET_ALLOW
    seccompOk && decide (o.budgetAfter ≤ o.bucketSize) && decide (o.burstAfter ≤ o.initialBurst)

/-- Buggy evaluator executing the mutated classic-BPF program via `execSeccompBpf` AND
    unclamped `force_replenish` (mirrors `patches/m04_seccomp_default_allow_and_bucket_overflow.diff`). -/
def m4BuggyEval (req : SeccompRateReq) : Option SeccompRateOut :=
  match tokenBucketNew req.bucketSize req.initialBurst req.refillTimeMs with
  | none => none
  | some tb0 =>
    let act := execSeccompBpf (compileBuggySeccompFilter req.expectedArch req.allowlist)
      ⟨req.arch, req.syscallNr⟩
    let (_, tb1) := tokenBucketReduce tb0 req.reduceTokens req.elapsedNs
    let budgetUnclamped := tb1.budget + req.forceAdd
    some {
      arch := req.arch
      expectedArch := req.expectedArch
      syscallNr := req.syscallNr
      actionCode := act
      bucketSize := tb1.size
      initialBurst := tb1.initialBurst
      budgetAfter := budgetUnclamped
      burstAfter := tb1.burst
    }

/-- Independent mutated P4 seccomp-BPF sub-predicate (fails on unlisted syscall fallback). -/
def m4SeccompBuggySafe (req : SeccompRateReq) : Bool :=
  match m4BuggyEval req with
  | none => true
  | some o =>
    let expectedKill :=
      (!decide (req.arch = req.expectedArch)) || (!syscallInList req.syscallNr req.allowlist)
    if expectedKill then Nat.beq o.actionCode SECCOMP_RET_KILL_PROCESS
    else Nat.beq o.actionCode SECCOMP_RET_ALLOW

/-- Independent mutated P4 `TokenBucket` sub-predicate (fails on unclamped `force_replenish`). -/
def m4BucketBuggySafe (req : SeccompRateReq) : Bool :=
  match m4BuggyEval req with
  | none => true
  | some o =>
    decide (o.budgetAfter ≤ o.bucketSize) && decide (o.burstAfter ≤ o.initialBurst)

/-- Safety check over M4 buggy evaluator: fails on fail-open seccomp OR unclamped budget. -/
def m4BuggySafe (req : SeccompRateReq) : Bool :=
  match m4BuggyEval req with
  | none => true
  | some o =>
    let expectedKill :=
      (!decide (req.arch = req.expectedArch)) || (!syscallInList req.syscallNr req.allowlist)
    let seccompOk :=
      if expectedKill then Nat.beq o.actionCode SECCOMP_RET_KILL_PROCESS
      else Nat.beq o.actionCode SECCOMP_RET_ALLOW
    seccompOk && decide (o.budgetAfter ≤ o.bucketSize) && decide (o.burstAfter ≤ o.initialBurst)

/-- Concrete M4 counterexample: unlisted `ptrace(101)` on `x86_64` + `force_replenish(900)`
    after consuming `200` from `size = 1000` (unclamped `budget = 1700 > 1000`). -/
def witnessM4 : SeccompRateReq :=
  { arch := AUDIT_ARCH_X86_64
    expectedArch := AUDIT_ARCH_X86_64
    syscallNr := 101
    allowlist := firecrackerCoreAllowlist
    bucketSize := 1000
    initialBurst := 0
    refillTimeMs := 1000
    reduceTokens := 200
    elapsedNs := 0
    forceAdd := 900 }

end BugInjection.Mutants.M4_SeccompDefaultAllowAndBucketOverflow
