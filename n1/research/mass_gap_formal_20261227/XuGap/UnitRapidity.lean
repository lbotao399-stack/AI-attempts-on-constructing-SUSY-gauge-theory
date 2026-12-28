import XuGap.SpatialSpin

/-!
# Parametrizing the image of the time axis on the future unit hyperboloid
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

theorem unitRapidity {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a^2-b^2 = 1) :
    ∃ t, Real.cosh t = a ∧ -Real.sinh t = b := by
  have k : 0 < a+b := by nlinarith
  have e : (a+b)⁻¹ = a-b := inv_eq_of_mul_eq_one_right (by nlinarith)
  refine ⟨-Real.log (a+b),?_⟩
  rw [Real.cosh_neg,Real.sinh_neg,neg_neg,Real.cosh_eq,Real.sinh_eq,Real.exp_neg,
    Real.exp_log k,e]
  constructor <;> ring

theorem unitDirection (x : Spatial) :
    ∃ u, spinRay u 0 = 1 ∧ spaceVector x = ‖x‖ • (spinRay u - euclidAxis 0) := by
  by_cases h : x = 0
  · exact ⟨spinUnit 0,spinUnit_ray_time 0,by simp [h]⟩
  have k : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have d : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ k]
  obtain ⟨u,hu⟩ := spatialSpin _ d
  refine ⟨u,?_,?_⟩
  · rw [hu,PiLp.add_apply,euclidAxis_read,if_pos rfl]
    exact add_zero _
  rw [hu,add_sub_cancel_left,map_smul,smul_inv_smul₀ k]

theorem momentum_space (v : Momentum) :
    v = v 0 • euclidAxis 0 + spaceVector (splitPosition v).2 := by
  ext i
  cases i using Fin.cases
  · rw [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,euclidAxis_read,if_pos rfl,mul_one]
    exact (add_zero _).symm
  next i =>
    rw [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,euclidAxis_read,if_neg (Ne.symm (Fin.succ_ne_zero i)),
      mul_zero,zero_add]
    rfl

#print axioms XuGap.unitRapidity
#print axioms XuGap.unitDirection
#print axioms XuGap.momentum_space

end XuGap
