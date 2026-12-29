import FirecrackerCodeCert.Spec.VirtioIndirectWrap

/-!
Negative control 03: `evalIndirectWrapOk` must NOT accept a nested `VRING_DESC_F_INDIRECT` table.
-/

open FirecrackerCodeCert.Spec

theorem neg_03_virtio_nested_indirect_must_fail :
    evalIndirectWrapOk ⟨16, 1, 0, true, 32, true⟩ = true := by
  decide
