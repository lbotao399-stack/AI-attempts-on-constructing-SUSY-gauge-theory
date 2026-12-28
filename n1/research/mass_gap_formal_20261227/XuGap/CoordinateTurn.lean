import XuGap.CoordinateMove

/-!
# Isometry, composition and inverse of the coordinate turns
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {i j k : Fin 4}

theorem planeMove_inner (i j : Fin 4) (t : ℝ) (w : Momentum) :
    ⟪planeMove i j t w,planeMove i j t w⟫_ℝ = ⟪w,w⟫_ℝ := by
  by_cases h : i = j
  · rw [h,planeMove_diag]
  rw [planeMove_expand h]
  have e (a : Fin 4) : ⟪w,euclidAxis a⟫_ℝ = w a := by rw [real_inner_comm,euclidAxis_inner]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    euclidAxis_inner,e,euclidAxis_read,if_neg h,if_neg (Ne.symm h),
    if_true]
  linear_combination (w i ^ 2+w j ^ 2)*Real.sin_sq_add_cos_sq t

theorem planeMove_norm (i j : Fin 4) (t : ℝ) (w : Momentum) :
    ‖planeMove i j t w‖ = ‖w‖ := by
  have e := planeMove_inner i j t w
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
  nlinarith [norm_nonneg w,norm_nonneg (planeMove i j t w)]

def coordinateTurn (p : PlanePair) (t : ℝ) : Momentum ≃ₗᵢ[ℝ] Momentum :=
  let T : Momentum →ₗᵢ[ℝ] Momentum :=
    ⟨planeMove p.1 p.2 t,planeMove_norm p.1 p.2 t⟩
  LinearIsometryEquiv.ofSurjective T
    ((LinearMap.injective_iff_surjective (f := T.toLinearMap)).mp T.injective)

theorem turn_read (p : PlanePair) (t : ℝ) (w : Momentum) :
    coordinateTurn p t w = planeMove p.1 p.2 t w := rfl

theorem turn_start (p : PlanePair) (w : Momentum) : coordinateTurn p 0 w = w := by
  rw [turn_read]
  by_cases h : p.1 = p.2
  · rw [h,planeMove_diag]
  simp [planeMove_expand h]

theorem turn_law (p : PlanePair) (t u : ℝ) (w : Momentum) :
    coordinateTurn p (t+u) w = coordinateTurn p t (coordinateTurn p u w) := by
  simp only [turn_read]
  by_cases h : p.1 = p.2
  · simp only [h,planeMove_diag]
  ext k
  by_cases a : p.1 = k
  · subst k
    simp only [planeMove_first h,planeMove_second h,Real.cos_add,Real.sin_add]
    ring
  by_cases b : p.2 = k
  · subst k
    simp only [planeMove_first h,planeMove_second h,Real.cos_add,Real.sin_add]
    ring
  simp only [planeMove_other a b]

theorem turn_inv (p : PlanePair) (t : ℝ) :
    (coordinateTurn p t).symm = coordinateTurn p (-t) := by
  apply LinearIsometryEquiv.ext
  intro w
  apply (coordinateTurn p t).injective
  rw [LinearIsometryEquiv.apply_symm_apply,← turn_law,add_neg_cancel,turn_start]

#print axioms XuGap.planeMove_inner
#print axioms XuGap.planeMove_norm
#print axioms XuGap.turn_read
#print axioms XuGap.turn_start
#print axioms XuGap.turn_law
#print axioms XuGap.turn_inv

end XuGap
