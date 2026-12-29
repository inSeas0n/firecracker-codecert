import FirecrackerCodeCert.Spec.SecuritySpec

/-!
Negative control 06: Anti-Goodhart Dual-TCB must NOT let 20,000 vendor LOC rescue a 10% Tier-1 breach.
-/

open FirecrackerCodeCert.Spec

theorem neg_06_anti_goodhart_vendor_gaming_must_fail :
    FirecrackerDualTcbDominance 10 100 20000 := by
  unfold FirecrackerDualTcbDominance
  decide
