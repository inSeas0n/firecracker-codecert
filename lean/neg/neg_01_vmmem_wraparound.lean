import FirecrackerCodeCert.Spec.GuestMemory

/-!
Negative control 01: `evalGuestRangeOk` must NOT accept `u64` wraparound (`2^64 - 16 + 32`).
-/

open FirecrackerCodeCert.Spec

theorem neg_01_vmmem_wraparound_must_fail :
    evalGuestRangeOk ⟨0, 65536, 18446744073709551600, 32⟩ = true := by
  decide
