import OsClock

/-!
# Products, adjoints and norms of regularized time evolution
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →L[ℂ] H}

theorem clock_cfc_mul (a : IsSelfAdjoint A) (s t : ℝ) :
    cfc (clock s) A * cfc (clock t) A = cfc (clock (s+t)) A * A := by
  have eq : (fun z => clock s z * clock t z) = fun z => clock (s+t) z * id z :=
    funext (clock_mul s t)
  rw [← cfc_mul _ _ A (clock_continuous s).continuousOn (clock_continuous t).continuousOn,
    eq,cfc_mul _ id A (clock_continuous _).continuousOn continuousOn_id,cfc_id ℂ A a.isStarNormal]

theorem clock_cfc_star (a : IsSelfAdjoint A) (t : ℝ) :
    star (cfc (clock t) A) * cfc (clock t) A = star A * A := by
  have eq : (fun z => star (clock t z) * clock t z) = fun z => star (id z) * id z :=
    funext (clock_star t)
  rw [← cfc_star,← cfc_mul _ _ A (clock_continuous t).star.continuousOn
    (clock_continuous t).continuousOn,eq,cfc_mul (fun z : ℂ => star (id z)) id A
    continuous_id.star.continuousOn continuousOn_id,cfc_star id,cfc_id ℂ A a.isStarNormal]

theorem clock_cfc_norm (a : IsSelfAdjoint A) (t : ℝ) (v : H) :
    ‖cfc (clock t) A v‖ = ‖A v‖ := by
  have y (B : H →L[ℂ] H) : ⟪B v,B v⟫_ℂ = ⟪v,(star B * B) v⟫_ℂ := by
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),
    y,y A,clock_cfc_star a]

#print axioms OsReflection.clock_cfc_mul
#print axioms OsReflection.clock_cfc_star
#print axioms OsReflection.clock_cfc_norm
end OsReflection
