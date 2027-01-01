import FrozenIntegral.Actual

/-! The cost of taking absolute values after the marginal projection is quadratic in the slope of the complex parameter. Scaling by the physical coupling leaves that slope unchanged. -/
namespace XuGap.ComponentBound
noncomputable section
open scoped BigOperators

open Filter Topology
open scoped ENNReal
variable {β : ℂ} {g K R M D u v : ℝ} {n d r : ℕ}

theorem slope (hp : 0 < β.re) :
    ‖β‖/β.re ≤ Real.exp ((β.im/β.re)^2/2) := by
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*((β.im/β.re)^2/2) = (β.im/β.re)^2 by norm_num; ring]
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [div_pow,Complex.sq_norm,Complex.normSq_apply,div_pow]
  field_simp
  exact le_of_eq (by ring)

theorem dimension (hp : 0 < β.re) (d : ℕ) :
    (‖β‖/β.re)^((d:ℝ)/2) ≤ Real.exp ((β.im/β.re)^2/4*d) := by
  refine (Real.rpow_le_rpow (by positivity) (slope hp) (by positivity : (0:ℝ) ≤ d/2)).trans_eq ?_
  rw [← Real.exp_mul]
  congr 1
  ring

theorem effective (hp : 0 < β.re) (hg : 0 < g) (d : ℕ) :
    (‖β*(g:ℂ)^2‖/(β*(g:ℂ)^2).re)^((d:ℝ)/2) ≤
      Real.exp ((β.im/β.re)^2/4*d) := by
  have e : (β*(g:ℂ)^2).re = β.re*g^2 := by
    simp [← Complex.ofReal_pow]
  rw [e,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg,
    mul_div_mul_right _ _ (by positivity : g^2 ≠ 0)]
  exact dimension hp d

theorem disk {B c ε : ℝ} (hm : 0 < M) (hc : 0 ≤ c)
    (low : M/3 ≤ β.re) (dist : ‖β-(B:ℂ)‖ ≤ c*M^(1-ε)) :
    |β.im/β.re| ≤ 3*c*M^(-ε) := by
  have re : 0 < β.re := by linarith
  have a : |β.im| ≤ c*M^(1-ε) := by
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using
      (Complex.abs_im_le_norm (β-(B:ℂ))).trans dist
  rw [abs_div,abs_of_pos re,div_le_iff₀ re]
  refine a.trans ?_
  rw [sub_eq_add_neg,Real.rpow_add hm,Real.rpow_one]
  calc
    _ = 3*c*M^(-ε)*(M/3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)

end
end XuGap.ComponentBound
#print axioms XuGap.ComponentBound.slope
#print axioms XuGap.ComponentBound.dimension
#print axioms XuGap.ComponentBound.effective
#print axioms XuGap.ComponentBound.disk
