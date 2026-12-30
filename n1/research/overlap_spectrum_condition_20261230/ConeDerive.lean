import ConeFuture
import ConeSupport

/-!
# The spectrum condition from the supercharge anticommutator
-/
noncomputable section
open scoped ComplexOrder ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace SUSYCone
variable {T : Theory}

theorem spectrum : Claim := by
  intro T h
  exact support Band.isClosed_forwardCone (fun v _ => future h v)

#print axioms SUSYCone.spectrum
end SUSYCone
