import Vendor.ConstellationCoreSingle
import FirecrackerCodeCert.Spec.Types
import FirecrackerCodeCert.Spec.SecuritySpec
import FirecrackerCodeCert.Spec.GuestMemory
import FirecrackerCodeCert.Spec.VirtioChain
import FirecrackerCodeCert.Spec.VirtioIndirectWrap
import FirecrackerCodeCert.Spec.SeccompRateLimiter
import FirecrackerCodeCert.Spec.VectorSchema
import FirecrackerCodeCert.Proofs.GuestMemoryProofs
import FirecrackerCodeCert.Proofs.VirtioChainProofs
import FirecrackerCodeCert.Proofs.VirtioIndirectWrapProofs
import FirecrackerCodeCert.Proofs.SeccompRateLimiterProofs
import FirecrackerCodeCert.Proofs.Compositional
import BugInjection.All

/-!
# Root Library Barrel (`FirecrackerCodeCert.lean`)

Re-exports all Spec, Proofs, and `BugInjection.All` modules so Palomar `leanexport`
resolves every certified theorem and disproof constant in a single pass while
keeping `FirecrackerCodeCert.Proofs.*` strictly free of `BugInjection.*` imports.
-/
