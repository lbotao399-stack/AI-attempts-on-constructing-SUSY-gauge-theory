import TargetMassCoefficients.Identity

/-! A real-variable estimate with no inverse density. It also covers events of zero vacuum weight. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped Real ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section

theorem tangent {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    2 * t * √(a * b + 2 * c ^ 2) ≤ t ^ 2 * a + b + 2 * t * (Real.sqrt 2 * c) := by
  have l : √(a * b + 2 * c ^ 2) ≤ √a * √b + Real.sqrt 2 * c := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have e : (√a * √b)^2 = a * b := by
      rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have f : (Real.sqrt 2 * c)^2 = 2 * c ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [add_sq, e, f]
    linarith [show 0 ≤ 2 * (√a * √b) * (Real.sqrt 2 * c) by positivity]
  refine (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2 * t)).trans ?_
  have e := sq_nonneg (t * √a - √b)
  rw [sub_sq, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb] at e
  linarith

theorem envelope {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 ≤ t → 2 * t * x ≤ t ^ 2 * a + b) : x ≤ √(a * b) := by
  by_cases hx : 0 < x
  · by_cases hz : a = 0
    · have hs := h (b / x + 1) (by positivity)
      rw [hz, mul_zero, zero_add, mul_assoc, add_mul, div_mul_cancel₀ _ hx.ne'] at hs
      linarith
    have he := h (x / a) (div_nonneg hx.le ha)
    have hp := lt_of_le_of_ne ha (Ne.symm hz)
    field_simp at he
    exact (Real.le_sqrt hx.le (mul_nonneg ha hb)).mpr (by nlinarith)
  · exact (le_of_not_gt hx).trans (Real.sqrt_nonneg _)

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.tangent
#print axioms TargetMassCoefficients.envelope
