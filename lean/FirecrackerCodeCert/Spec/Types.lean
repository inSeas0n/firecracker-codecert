/-!
# Normative Types & Constants for `FirecrackerCodeCert` (`rust-vmm` + AWS Firecracker)

Compact, zero-dependency shared types imported by Tier-1 `SecuritySpec.lean`.
All numeric constants match pinned `vm-memory 0.18.0`, `virtio-queue 0.18.0`
(OASIS VirtIO 1.2), Firecracker `rate_limiter`, and Linux `<linux/seccomp.h>`.
-/

namespace FirecrackerCodeCert.Spec

/-- 64-bit guest physical address modulus (`2^64`). -/
abbrev U64_MOD : Nat := 18446744073709551616

/-- 32-bit VirtIO descriptor chain byte-length limit (`2^32`, VirtIO 1.2 §2.7.5.2). -/
abbrev U32_MOD : Nat := 4294967296

/-- 16-bit VirtIO split-ring index modulus (`2^16`). -/
abbrev U16_MOD : Nat := 65536

/-- Maximum `u16` value (`65535`). -/
abbrev U16_MAX : Nat := 65535

/-- Maximum VirtIO split-ring queue size (`virtio-queue::MAX_QUEUE_SIZE = 32768`). -/
abbrev VIRTIO_MAX_QUEUE_SIZE : Nat := 32768

/-- VirtIO split descriptor size / alignment (`VRING_DESC_ALIGN_SIZE = 16`). -/
abbrev VIRTIO_DESC_ALIGN : Nat := 16

/-- Linux `SECCOMP_RET_KILL_PROCESS` (`0x80000000`). -/
abbrev SECCOMP_RET_KILL_PROCESS : Nat := 2147483648

/-- Linux `SECCOMP_RET_ALLOW` (`0x7fff0000`). -/
abbrev SECCOMP_RET_ALLOW : Nat := 2147418112

/-- Linux `AUDIT_ARCH_X86_64` (`0xC000003E`). -/
abbrev AUDIT_ARCH_X86_64 : Nat := 3221225534

/-- Linux `AUDIT_ARCH_AARCH64` (`0xC00000B7`). -/
abbrev AUDIT_ARCH_AARCH64 : Nat := 3221225655

/-- Maximum Linux kernel classic-BPF filter length (`BPF_MAXINSNS = 4096`). -/
abbrev BPF_MAX_INSNS : Nat := 4096

/-- Output witness for P1 (`vm-memory` wrap-free guest physical address containment). -/
structure GuestRangeOut where
  regionBase : Nat
  regionLen : Nat
  addr : Nat
  len : Nat
  relOffset : Nat
  deriving DecidableEq, Repr

/-- Output witness for P2 (`virtio-queue` acyclic TTL-bounded split-ring descriptor walk). -/
structure DescChainOut where
  queueSize : Nat
  headIdx : Nat
  stepsTaken : Nat
  totalBytes : Nat
  terminatedAcyclic : Bool
  deriving DecidableEq, Repr

/-- Output witness for P3 (`virtio-queue` indirect table non-nesting & `u16` avail wrap). -/
structure IndirectWrapOut where
  queueSize : Nat
  pendingCount : Nat
  isIndirect : Bool
  indirectLen : Nat
  tableEntries : Nat
  nestedIndirect : Bool
  deriving DecidableEq, Repr

/-- Output witness for P4 (Firecracker seccomp-BPF fail-closed kill + `TokenBucket` conservation). -/
structure SeccompRateOut where
  arch : Nat
  expectedArch : Nat
  syscallNr : Nat
  actionCode : Nat
  bucketSize : Nat
  initialBurst : Nat
  budgetAfter : Nat
  burstAfter : Nat
  deriving DecidableEq, Repr

end FirecrackerCodeCert.Spec
