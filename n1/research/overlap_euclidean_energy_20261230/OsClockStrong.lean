import OsClockCont

/-!
# Strong continuity follows from norm continuity on the dense regularized vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}
variable {B : ℝ → H →L[ℂ] H}

theorem extend_clock_strong (a : IsSelfAdjoint A) (d : DenseRange A)
    (h : ∀ t v, B t (A v) = cfc (clock t) A v)
    (n : ∀ t v, ‖B t v‖ = ‖v‖) (v : H) :
    Continuous (fun t => B t v) := by
  have j : Continuous (fun x : ℝ × H => B x.1 x.2) := by
    refine continuous_prod_of_dense_continuous_lipschitzWith' _ 1 d ?_ ?_
    · intro t
      have x : Isometry (B t) := AddMonoidHomClass.isometry_of_norm _ (n t)
      exact x.lipschitz
    · rintro _ ⟨u,rfl⟩
      simp only [h]
      exact (clock_cfc_continuous a).clm_apply continuous_const
  exact j.comp (continuous_id.prodMk continuous_const)

#print axioms OsReflection.extend_clock_strong
end OsReflection
