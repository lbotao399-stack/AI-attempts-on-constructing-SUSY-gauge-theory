import XuGap.PolePair

/-!
# Real spacelike separations through two common poles

Three real linear equations on the four-vector supply the normal.
The midpoint identity supplies the fourth equation. Opposite poles
force the zeroth component to vanish.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

structure PolarCircle (z a : ℂ) where
  w : Momentum
  unit : ‖w‖ = 1
  spatial : w 0 = 0
  north : ⟪w,spinRay (spinLine z)⟫_ℝ = 0
  south : ⟪w,spinRay (spinOther z)⟫_ℝ = 0
  plus : ⟪w,spinRay (circleSpin z a)⟫_ℝ = 0
  minus : ⟪w,spinRay (circleSpin z (-a))⟫_ℝ = 0

theorem three_normal (u v x : Momentum) :
    ∃ w : Momentum, ‖w‖ = 1 ∧ ⟪w,u⟫_ℝ = 0 ∧ ⟪w,v⟫_ℝ = 0 ∧ ⟪w,x⟫_ℝ = 0 := by
  let T : Momentum →ₗ[ℝ] Fin 3 → ℝ :=
    LinearMap.pi ![innerₗ Momentum u,innerₗ Momentum v,innerₗ Momentum x]
  have hk : LinearMap.ker T ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [Momentum,finrank_euclideanSpace]
  obtain ⟨y,hy,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have e : T (‖y‖⁻¹ • y) = 0 := by
    rw [map_smul,show T y = 0 from hy,smul_zero]
  refine ⟨‖y‖⁻¹ • y,?_,?_,?_,?_⟩
  · rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · rw [real_inner_comm]
    exact congrFun e 0
  · rw [real_inner_comm]
    exact congrFun e 1
  · rw [real_inner_comm]
    exact congrFun e 2

theorem polar_circle (z a : ℂ) : Nonempty (PolarCircle z a) := by
  obtain ⟨w,hu,hn,hs,hp⟩ :=
    three_normal (spinRay (spinLine z)) (spinRay (spinOther z)) (spinRay (circleSpin z a))
  have hz := spinRay_poles z w
  have hm := spinRay_sum z a w
  rw [hn,hs,add_zero] at hz
  rw [hp,hn,hs,zero_add,mul_zero,mul_zero,add_zero] at hm
  have ht := add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg z)
  exact ⟨⟨w,hu,(mul_eq_zero.mp hz.symm).resolve_left (by positivity),hn,hs,hp,hm⟩⟩

end XuGap
