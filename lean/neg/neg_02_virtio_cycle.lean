import FirecrackerCodeCert.Spec.VirtioChain

/-!
Negative control 02: `evalTableChainOk` must NOT accept a 2-cycle descriptor ring (`0 -> 1 -> 0`).
-/

open FirecrackerCodeCert.Spec

theorem neg_02_virtio_cycle_must_fail :
    evalTableChainOk [⟨4096, 64, true, 1⟩, ⟨8192, 64, true, 0⟩] 4 0 = true := by
  decide
