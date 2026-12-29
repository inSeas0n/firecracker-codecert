import Vendor.ConstellationCoreSingle
import FirecrackerCodeCert.Spec.Types

/-!
# Tier-2 Executable Model for Pillar 1: `rust-vmm/vm-memory` Guest Physical Memory Containment

Mirrors `vm-memory 0.18.0`:
- `src/address.rs`: `GuestAddress::checked_add`, `checked_offset_from`
- `src/mmap/mod.rs`: `GuestRegionMmap::with_arc` (`guest_base.0.checked_add(size)`)
- `src/region.rs`: `GuestMemoryRegion::check_address`, `checked_offset`, `GuestRegionCollection::from_arc_regions`
- `src/guest_memory.rs`: `GuestMemoryBackend::check_range`, `find_region`

Natively consumes `ConstellationCore.ByteSec`, `ConstellationCore.MemLayout`,
`ConstellationCore.Protocol`, and `ConstellationCore.BugCert`.
-/

namespace FirecrackerCodeCert.Spec

open ConstellationCore.ByteSec
open ConstellationCore.MemLayout
open ConstellationCore.Protocol
open ConstellationCore.BugCert

/-- Checked `u64` addition matching `GuestAddress::checked_add`. -/
def checkedAddU64 (a b : Nat) : Option Nat :=
  match decide (a + b < U64_MOD) with
  | true => some (a + b)
  | false => none

/-- Checked `u64` subtraction matching `GuestAddress::checked_offset_from`. -/
def checkedSubU64 (a b : Nat) : Option Nat :=
  match decide (b ≤ a) with
  | true => some (a - b)
  | false => none

/-- Request for `vm-memory` single-region containment check. -/
structure GuestRangeReq where
  regionBase : Nat
  regionLen : Nat
  addr : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- Clean Tier-2 evaluator for `vm-memory` wrap-free address addition and region containment. -/
def evalGuestRange (req : GuestRangeReq) : Option GuestRangeOut :=
  match decide (0 < req.regionLen) with
  | false => none
  | true =>
    match checkedAddU64 req.regionBase req.regionLen with
    | none => none
    | some regionEnd =>
      match checkedAddU64 req.addr req.len with
      | none => none
      | some accessEnd =>
        match decide (req.regionBase ≤ req.addr) with
        | false => none
        | true =>
          match decide (req.addr < regionEnd) with
          | false => none
          | true =>
            match decide (accessEnd ≤ regionEnd) with
            | false => none
            | true =>
              some {
                regionBase := req.regionBase
                regionLen := req.regionLen
                addr := req.addr
                len := req.len
                relOffset := req.addr - req.regionBase
              }

/-- Boolean acceptance wrapper for `evalGuestRange` (used in Diffo golden vectors). -/
def evalGuestRangeOk (req : GuestRangeReq) : Bool :=
  match evalGuestRange req with
  | some _ => true
  | none => false

/-- Check two sorted guest memory regions `[b1, b1+l1)` and `[b2, b2+l2)` are non-empty,
    non-overflowing, sorted, and strictly non-overlapping (`GuestRegionCollection::from_arc_regions`). -/
def checkTwoRegionsDisjoint (b1 l1 b2 l2 : Nat) : Bool :=
  decide (0 < l1) &&
  decide (0 < l2) &&
  decide (b1 + l1 < U64_MOD) &&
  decide (b2 + l2 < U64_MOD) &&
  decide (b1 + l1 ≤ b2)

/-- Aligned guest-RAM subrange bridge directly invoking `ConstellationCore.MemLayout.mmapSubrangeSafe`. -/
def checkAlignedGuestMmap (regionLen baseOff subOff subLen align : Nat) : Bool :=
  mmapSubrangeSafe baseOff subOff subLen regionLen align

/-- Operational core state for tracking cumulative guest-RAM accesses across a VM lifetime. -/
structure GuestMemCore where
  regionBase : Nat
  regionLen : Nat
  accessCount : Nat
  lastAccessEnd : Nat
  outOfBounds : Bool
  deriving DecidableEq, Repr

/-- Initial state: valid non-empty non-overflowing guest RAM region with zero accesses. -/
def guestMemInitCore (base len : Nat) (s : GuestMemCore) : Prop :=
  0 < len ∧ base + len < U64_MOD ∧
  s = ⟨base, len, 0, base, false⟩

/-- Operational violation observer: flags if any access escapes `[regionBase, regionBase + regionLen]`
    or wraps `u64` (used symmetrically in clean and bug-injected systems). -/
def guestMemViol (s : GuestMemCore) : Bool :=
  s.outOfBounds || decide (U64_MOD ≤ s.lastAccessEnd) ||
  decide (s.regionBase + s.regionLen < s.lastAccessEnd)

/-- Operational clean transition: admits an access only when `evalGuestRange` succeeds,
    recording `accessEnd` and symmetric observer flag. -/
inductive GuestMemRawStep : GuestMemCore → GuestMemCore → Prop
  | access (s : GuestMemCore) (addr len : Nat) (o : GuestRangeOut)
      (hValid : evalGuestRange ⟨s.regionBase, s.regionLen, addr, len⟩ = some o) :
      GuestMemRawStep s
        ⟨s.regionBase, s.regionLen, s.accessCount + 1, o.addr + o.len,
         s.outOfBounds || decide (U64_MOD ≤ o.addr + o.len) ||
         decide (s.regionBase + s.regionLen < o.addr + o.len)⟩

/-- Observed transition system for `vm-memory` guest RAM containment via `ConstellationCore.BugCert.obsSys`. -/
def guestMemObsSys (base len : Nat) : TransSys (ObsState GuestMemCore) :=
  obsSys (guestMemInitCore base len) GuestMemRawStep guestMemViol

end FirecrackerCodeCert.Spec
