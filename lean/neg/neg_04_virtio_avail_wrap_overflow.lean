import FirecrackerCodeCert.Spec.VirtioIndirectWrap

/-!
Negative control 04: `evalIndirectWrapOk` must NOT accept `u16` wrap pending count `17 > 16`.
-/

open FirecrackerCodeCert.Spec

theorem neg_04_virtio_avail_wrap_overflow_must_fail :
    evalIndirectWrapOk ⟨16, 16, 65535, false, 0, false⟩ = true := by
  decide
