import PuOpen

/-!
# Purity makes positive squares scalar
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorPurity
variable {T : Theory}

theorem square_interval (B : T.H →L[ℂ] T.H) :
    Interval T (B.adjoint.comp B) (‖B‖ ^ 2) := by
  refine ⟨?_,?_,?_⟩
  · rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint]
  · have h := B.adjoint.opNorm_comp_le B
    simpa [pow_two] using h
  · intro v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
      ← RCLike.re_eq_complex_re,inner_self_eq_norm_sq]
    simpa [mul_pow] using And.intro (sq_nonneg ‖B v‖)
      (pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm v) 2)

theorem square_scalar (s : Seed T) (q : Parts T)
    (B : T.H →L[ℂ] T.H) (p : Single T B) :
    ∃ z : ℂ, B.adjoint.comp B = z • (1 : T.H →L[ℂ] T.H) := by
  have d := MixedVacuum.product s (star_test s p) p
  have r : Represents T (functional T (B.adjoint.comp B)) (B.adjoint.comp B) := fun _ => rfl
  obtain ⟨z,_,_,e⟩ := q _ _ (sq_nonneg _) (dominated s d (square_interval B) r)
  refine ⟨z,DominatedState.unique s d (multiple s z) r ?_⟩
  intro A
  rw [e,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,inner_smul_right]

#print axioms SectorPurity.square_interval
#print axioms SectorPurity.square_scalar
end SectorPurity
