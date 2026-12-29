import Vendor.ConstellationCoreSingle
import FirecrackerCodeCert.Spec.Types

/-!
# Tier-2 Executable Model for Pillar 4: Firecracker Seccomp-BPF & `TokenBucket` Rate Limiter

Mirrors:
- `firecracker/src/seccompiler/src/{lib.rs, types.rs}` & `src/vmm/src/seccomp.rs` +
  Linux classic-BPF (`<linux/seccomp.h>`, `<linux/filter.h>`) bytecode filter semantics:
  validates `AUDIT_ARCH` first, dispatches allowlisted syscalls, and terminates strictly
  with `SECCOMP_RET_KILL_PROCESS` on wrong architecture or unlisted syscall.
- `firecracker/src/vmm/src/rate_limiter/mod.rs`: `TokenBucket::{new, auto_replenish,
  force_replenish, reduce}` maintaining `0 <= budget <= size` and `0 <= burst <= initialBurst`.

Natively consumes `ConstellationCore.OSKernel` (`RightsMask`, `effectiveRights`,
`landlock_restrict_monotone`).
-/

namespace FirecrackerCodeCert.Spec

open ConstellationCore.OSKernel

/-- Classic-BPF instruction subset matching Firecracker's compiled seccomp filter layout. -/
inductive BpfOp where
  | ldArch
  | ldNr
  | jeqK (imm jt jf : Nat)
  | retK (action : Nat)
  deriving DecidableEq, Repr

/-- Linux `struct seccomp_data` projection (`nr`, `arch`). -/
structure SeccompInput where
  arch : Nat
  syscallNr : Nat
  deriving DecidableEq, Repr

/-- Constructive membership check for a syscall number in a `Nat` allowlist (`0` choice). -/
def syscallInList (nr : Nat) : List Nat → Bool
  | [] => false
  | x :: xs =>
    match decide (x = nr) with
    | true => true
    | false => syscallInList nr xs

/-- Compile a Firecracker-style strict allowlist into a classic-BPF instruction list:
    `[ldArch, jeqK expectedArch 1 0, retK KILL_PROCESS, ldNr, ...jeqK rules..., retK KILL_PROCESS]`. -/
def compileSyscallChecks : List Nat → List BpfOp
  | [] => [.retK SECCOMP_RET_KILL_PROCESS]
  | nr :: rest =>
    .jeqK nr 0 1 :: .retK SECCOMP_RET_ALLOW :: compileSyscallChecks rest

/-- Compile a full fail-closed Firecracker seccomp-BPF program for `expectedArch` and `allowlist`. -/
def compileSeccompFilter (expectedArch : Nat) (allowlist : List Nat) : List BpfOp :=
  [.ldArch, .jeqK expectedArch 1 0, .retK SECCOMP_RET_KILL_PROCESS, .ldNr] ++
    compileSyscallChecks allowlist

/-- Total instruction lookup into a BPF program. -/
def lookupBpf : List BpfOp → Nat → Option BpfOp
  | [], _ => none
  | ins :: _, 0 => some ins
  | _ :: rest, n + 1 => lookupBpf rest n

/-- Fuel-bounded classic-BPF interpreter (returns `SECCOMP_RET_KILL_PROCESS` on fuel exhaustion
    or out-of-bounds PC, mirroring fail-closed kernel verification). -/
def execBpfAux (prog : List BpfOp) (inp : SeccompInput) : Nat → Nat → Nat → Nat
  | 0, _, _ => SECCOMP_RET_KILL_PROCESS
  | fuel + 1, pc, acc =>
    match lookupBpf prog pc with
    | none => SECCOMP_RET_KILL_PROCESS
    | some ins =>
      match ins with
      | .ldArch => execBpfAux prog inp fuel (pc + 1) inp.arch
      | .ldNr => execBpfAux prog inp fuel (pc + 1) inp.syscallNr
      | .jeqK imm jt jf =>
        let nextPc :=
          match decide (acc = imm) with
          | true => pc + 1 + jt
          | false => pc + 1 + jf
        execBpfAux prog inp fuel nextPc acc
      | .retK action => action

/-- Execute a compiled seccomp-BPF program with fuel `prog.length + 1`. -/
def execSeccompBpf (prog : List BpfOp) (inp : SeccompInput) : Nat :=
  execBpfAux prog inp (prog.length + 1) 0 0

/-- Direct semantic evaluation of Firecracker's compiled allowlist filter. -/
def evalCompiledSeccomp (expectedArch : Nat) (allowlist : List Nat) (inp : SeccompInput) : Nat :=
  execSeccompBpf (compileSeccompFilter expectedArch allowlist) inp

/-- Firecracker `TokenBucket` state projection (exact `Nat` nanoseconds). -/
structure TokenBucketModel where
  size : Nat
  initialBurst : Nat
  refillTimeMs : Nat
  budget : Nat
  burst : Nat
  deriving DecidableEq, Repr

/-- Construct a `TokenBucket` matching `TokenBucket::new_with_clock` (rejects 0 size or 0 refill). -/
def tokenBucketNew (size initialBurst refillTimeMs : Nat) : Option TokenBucketModel :=
  match decide (0 < size) with
  | false => none
  | true =>
    match decide (0 < refillTimeMs) with
    | false => none
    | true => some ⟨size, initialBurst, refillTimeMs, size, initialBurst⟩

/-- Replenish `TokenBucket` by `elapsedNs` nanoseconds matching `auto_replenish`,
    clamping strictly at `size` (`0 <= budget <= size`) via `ConstellationCore.CoopProof.natMin`. -/
def tokenBucketAutoReplenish (tb : TokenBucketModel) (elapsedNs : Nat) : TokenBucketModel :=
  match decide (1000000 * tb.refillTimeMs ≤ elapsedNs) with
  | true => { tb with budget := tb.size }
  | false =>
    { tb with
      budget := ConstellationCore.CoopProof.natMin
        (tb.budget + (elapsedNs * tb.size) / (1000000 * tb.refillTimeMs)) tb.size }

/-- Manual replenishment matching `TokenBucket::force_replenish`:
    if `burst > 0`, clamps `burst` to `initialBurst`; otherwise clamps `budget` to `size`. -/
def tokenBucketForceReplenish (tb : TokenBucketModel) (tokens : Nat) : TokenBucketModel :=
  match decide (0 < tb.burst) with
  | true => { tb with burst := ConstellationCore.CoopProof.natMin (tb.burst + tokens) tb.initialBurst }
  | false => { tb with budget := ConstellationCore.CoopProof.natMin (tb.budget + tokens) tb.size }

/-- Helper: consume `tokens` after auto-replenishment (`OverConsumption` -> empty, `Failure` -> unchanged). -/
def tokenBucketConsumeAfterReplenish (tb : TokenBucketModel) (tokens : Nat) : Bool × TokenBucketModel :=
  match decide (tb.size < tokens) with
  | true => (false, { tb with budget := 0 })
  | false =>
    match decide (tb.budget < tokens) with
    | true => (false, tb)
    | false => (true, { tb with budget := tb.budget - tokens })

/-- Consume `tokens` from `TokenBucket` matching `TokenBucket::reduce` (returns `(accepted, newTb)`). -/
def tokenBucketReduce (tb : TokenBucketModel) (tokens elapsedNs : Nat) : Bool × TokenBucketModel :=
  match decide (0 < tb.burst) with
  | true =>
    match decide (tokens ≤ tb.burst) with
    | true => (true, { tb with burst := tb.burst - tokens })
    | false =>
      match decide (tokens - tb.burst ≤ tb.budget) with
      | true => (true, { tb with burst := 0, budget := tb.budget - (tokens - tb.burst) })
      | false =>
        tokenBucketConsumeAfterReplenish
          (tokenBucketAutoReplenish { tb with burst := 0 } elapsedNs)
          (tokens - tb.burst)
  | false =>
    match decide (tokens ≤ tb.budget) with
    | true => (true, { tb with budget := tb.budget - tokens })
    | false =>
      tokenBucketConsumeAfterReplenish (tokenBucketAutoReplenish tb elapsedNs) tokens

/-- Request for Pillar 4 combined Seccomp-BPF + TokenBucket verification. -/
structure SeccompRateReq where
  arch : Nat
  expectedArch : Nat
  syscallNr : Nat
  allowlist : List Nat
  bucketSize : Nat
  initialBurst : Nat
  refillTimeMs : Nat
  reduceTokens : Nat
  elapsedNs : Nat
  forceAdd : Nat
  deriving DecidableEq, Repr

/-- Clean Tier-2 evaluator for Pillar 4 (`SeccompBpfDefaultKillAndTokenConservation`). -/
def evalSeccompRate (req : SeccompRateReq) : Option SeccompRateOut :=
  match tokenBucketNew req.bucketSize req.initialBurst req.refillTimeMs with
  | none => none
  | some tb0 =>
    let (_, tb1) := tokenBucketReduce tb0 req.reduceTokens req.elapsedNs
    let tb2 := tokenBucketForceReplenish tb1 req.forceAdd
    let act := evalCompiledSeccomp req.expectedArch req.allowlist ⟨req.arch, req.syscallNr⟩
    some {
      arch := req.arch
      expectedArch := req.expectedArch
      syscallNr := req.syscallNr
      actionCode := act
      bucketSize := tb2.size
      initialBurst := tb2.initialBurst
      budgetAfter := tb2.budget
      burstAfter := tb2.burst
    }

/-- Standard Firecracker VMM core syscall allowlist subset used across golden vectors & C11 parity:
    `read(0)`, `write(1)`, `close(3)`, `fstat(5)`, `lseek(8)`, `mmap(9)`, `munmap(11)`,
    `brk(12)`, `ioctl(16)`, `readv(19)`, `writev(20)`, `exit(60)`, `futex(202)`, `exit_group(231)`. -/
def firecrackerCoreAllowlist : List Nat :=
  [0, 1, 3, 5, 8, 9, 11, 12, 16, 19, 20, 60, 202, 231]

/-- Project an allowlist policy onto `ConstellationCore.OSKernel.RightsMask` over a fixed syscall table. -/
def toSyscallRightsMask (allowlist : List Nat) (table : List Nat) : RightsMask :=
  table.map (fun nr => syscallInList nr allowlist)

end FirecrackerCodeCert.Spec
