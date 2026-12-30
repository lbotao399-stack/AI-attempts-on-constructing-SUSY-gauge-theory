import FdClaim
import ChVDense

/-!
# A continuous linear identity on compact profiles extends to all Schwartz tests
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

theorem detect (L : Test →ₗ[ℂ] ℂ) (h : Continuous L)
    (z : ∀ f : Test, HasCompactSupport f → L f = 0) (f : Test) : L f = 0 := by
  let p := (normSeminorm ℂ ℂ).comp L
  have c : Continuous p := h.norm
  obtain ⟨s,C,_,b⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E4 ℂ) p c
  exact ChiralValues.detect L s (C : ℝ) (fun g => b g) z f

#print axioms FieldReconstruction.detect
end FieldReconstruction
