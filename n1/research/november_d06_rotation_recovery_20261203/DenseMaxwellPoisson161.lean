import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D06DenseMaxwellPoisson

theorem innovation_projection
    (x y : ℚ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    0 ≤ x*y ∧ 2*(x*y) ≤ x+y ∧
      (x+y)/2 ≤ 1-(1-x)*(1-y) ∧ 1-(1-x)*(1-y) ≤ x+y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

theorem factorized_tensor_quotients
    (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx16 : x ≤ 16) :
    4*x*y ≤ (x+y)^2 ∧ x*y ≤ 16*(x+y) := by
  constructor
  · nlinarith [sq_nonneg (x-y)]
  · have h := mul_nonneg (sub_nonneg.mpr hx16) hy
    nlinarith

theorem scalar_coercive_pullback
    (b c v u : ℚ) (hc : c ≤ b/2)
    (hu : 0 ≤ u) (h : b*u-c*u=v) : b*u ≤ 2*v := by
  have hh : 0 ≤ (b/2-c)*u := mul_nonneg (sub_nonneg.mpr hc) hu
  nlinarith

theorem dense_schedule_scale
    (theta lam : ℚ) (ht : 0 < theta) (hl : 0 < lam) :
    0 < theta*lam/6 ∧ (theta*lam/6)*6 = theta*lam := by
  constructor
  · exact div_pos (mul_pos ht hl) (by norm_num)
  · ring

theorem source_slow_mode_le
    (la δ c : ℚ) (hla : 0 ≤ la) (hδ : la ≤ δ) :
    (la*c)^2 ≤ δ^2*c^2 := by
  have hd : 0 ≤ δ := hla.trans hδ
  have h : la^2 ≤ δ^2 := by
    have h' := mul_nonneg (sub_nonneg.mpr hδ) (add_nonneg hd hla)
    nlinarith
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg c)

theorem maxwell_band_exponents :
    -(2:ℚ)+8/5+2*(4/3)=34/15 ∧
    -(2:ℚ)+8/5+2*(41/30)=7/3 ∧
    -(2:ℚ)+8/5+4/3=14/15 := by norm_num

theorem energy_dual_suffices
    (r : ℚ) (hr : 0 < r) :
    0 < -(2:ℚ)+8/5+2*(1/5+r) ∧
    0 < -(2:ℚ)+8/5+4/3 := by
  constructor <;> linarith

#print axioms innovation_projection
#print axioms factorized_tensor_quotients
#print axioms scalar_coercive_pullback
#print axioms dense_schedule_scale
#print axioms source_slow_mode_le
#print axioms maxwell_band_exponents
#print axioms energy_dual_suffices

end D06DenseMaxwellPoisson
