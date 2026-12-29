import Vendor.ConstellationCoreSingle
import FirecrackerCodeCert.Spec.GuestMemory

/-!
# BugInjection Mutant M1 — Witness (`vm-memory` Wrapping `GuestAddress::checked_add`)

Targets `third_party/vm-memory/src/address.rs::impl_address_ops!::checked_add`:
replacing `self.0.checked_add(other).map($T)` with `Some($T(self.0.wrapping_add(other)))`
allows a guest physical address near `u64::MAX` (`2^64 - 16 + 32 -> 16`) to wrap back
into mapped guest RAM `[0, 0x10000)` and pass `check_address` / `checked_offset`.
-/

namespace BugInjection.Mutants.M1_VmMemWrappingGpaAdd

open FirecrackerCodeCert.Spec

/-- Clean `vm-memory` `checked_add` containment check: rejects wraparound (`a + b >= 2^64`). -/
def m1CleanSafe (req : GuestRangeReq) : Bool :=
  match evalGuestRange req with
  | none => true
  | some o => decide (o.addr + o.len < U64_MOD ∧ o.addr + o.len ≤ o.regionBase + o.regionLen)

/-- Buggy `wrapping_add` evaluator mirroring `patches/m01_vmmem_wrapping_gpa_add.diff`. -/
def m1BuggyEval (req : GuestRangeReq) : Option GuestRangeOut :=
  if decide (0 < req.regionLen) then
    let regionEnd := (req.regionBase + req.regionLen) % U64_MOD
    let wrappedEnd := (req.addr + req.len) % U64_MOD
    if decide (req.regionBase ≤ wrappedEnd) && decide (wrappedEnd ≤ regionEnd) then
      some ⟨req.regionBase, req.regionLen, req.addr, req.len, wrappedEnd - req.regionBase⟩
    else none
  else none

/-- Safety predicate over the buggy `wrapping_add` evaluator: fails if accepted output wraps `u64`. -/
def m1BuggySafe (req : GuestRangeReq) : Bool :=
  match m1BuggyEval req with
  | none => true
  | some o => decide (o.addr + o.len < U64_MOD ∧ o.addr + o.len ≤ o.regionBase + o.regionLen)

/-- Concrete `u64` wraparound counterexample: `addr = 2^64 - 16`, `len = 32` wraps to `16 < 65536`. -/
def witnessM1 : GuestRangeReq :=
  { regionBase := 0
    regionLen := 65536
    addr := 18446744073709551600
    len := 32 }

end BugInjection.Mutants.M1_VmMemWrappingGpaAdd
