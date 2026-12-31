import MarkedProduct.Rescale
import Mathlib.Tactic.GCongr

/-! A single absolute tolerance for the unrescaled, smeared mass comparison suffices at every rho in the physical annulus. -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

theorem divide_error {z : ℂ} {ρ L c : ℝ} (p : 0 < L) (y : 1/L < ρ) (h : 0 < c)
    (v : ‖z - (ρ:ℂ)^2*c‖ ≤ (1/L)^2*(c/2)) :
    ‖z / (ρ:ℂ)^2 - c‖ ≤ 1/2*c := by
  have r := (one_div_pos.mpr p).trans y
  have w : (ρ:ℂ)^2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr r.ne')
  rw [div_sub' w, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos r, div_le_iff₀ (sq_pos_of_pos r)]
  refine v.trans ?_
  rw [mul_comm ((1/L)^2),div_eq_mul_one_div c,mul_comm c]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (one_div_pos.mpr p).le y.le 2)
    (by positivity)

theorem scale_error {z : ℂ} {d c : ℝ} (r : 0 < d)
    (v : ‖z-c‖ ≤ (1:ℝ)/2*c) :
    ‖(d:ℂ)*z - ↑(d*c)‖ ≤ (1:ℝ)/2*(d*c) := by
  rw [Complex.ofReal_mul, ← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r,
    mul_left_comm ((1:ℝ)/2)]
  exact mul_le_mul_of_nonneg_left v r.le

end MarkedProduct

#print axioms MarkedProduct.divide_error
#print axioms MarkedProduct.scale_error
