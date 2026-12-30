import FdEnergyClaim
import FdContinuity
import GoT.Lib.Deriv

/-!
# A Schwartz bound absorbs one more derivative of the profile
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

theorem derivative_bound (s : Finset (ℕ × ℕ)) :
    ∃ (D : ℝ) (t : Finset (ℕ × ℕ)), 0 ≤ D ∧ ∀ f : Test,
      s.sup (schwartzSeminormFamily ℂ E4 ℂ) f +
      s.sup (schwartzSeminormFamily ℂ E4 ℂ) (dt 0 f) ≤
        D * t.sup (schwartzSeminormFamily ℂ E4 ℂ) f := by
  let L : Test →L[ℂ] Test :=
    LineDeriv.iteratedLineDerivOpCLM ℂ ℂ (fun _ : Fin 1 => EuclideanSpace.single (0 : Fin 4) 1)
  let p := s.sup (schwartzSeminormFamily ℂ E4 ℂ)
  let q : Seminorm ℂ Test := p + p.comp L.toLinearMap
  have c : Continuous q := (continuous_sup s).add ((continuous_sup s).comp L.continuous)
  obtain ⟨t,D,_,b⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E4 ℂ) q c
  exact ⟨D,t,D.2,fun f => b f⟩

#print axioms FieldReconstruction.derivative_bound
end FieldReconstruction
