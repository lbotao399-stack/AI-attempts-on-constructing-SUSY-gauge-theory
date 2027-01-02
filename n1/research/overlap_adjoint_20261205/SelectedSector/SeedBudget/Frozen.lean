import SeedBudget.Incidence

/-! The actual complex chart constant in three colors pays exactly the inverse cubic coupling. Only a positive Haar density and the upper effective norm are used. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open Filter Topology
variable {g₀ g r t σ c M : ℝ} {β : ℂ}

variable {j D : ℝ}

def chart (j : ℝ) (β : ℂ) : ℂ :=
  (((2*Real.pi:ℝ):ℂ)/β)^(((3/2:ℝ):ℂ)) * (j:ℂ)

def deficit (j D : ℝ) := (D/(2*Real.pi))^(3/2:ℝ)*j⁻¹

theorem chart_norm (hj : 0 < j) (β : ℂ) :
    ‖(chart j β)⁻¹‖ = deficit j ‖β‖ := by
  unfold chart deficit
  rw [norm_inv,norm_mul,Complex.norm_cpow_real,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),abs_of_pos hj,
    mul_inv,← Real.inv_rpow (by positivity),inv_div]

theorem chart_poly (hj : 0 < j) (hg : 0 < g) (hβ : ‖β*(g:ℂ)^2‖ ≤ D) :
    ‖(chart j β)⁻¹‖ ≤ deficit j D * (1/g)^3 := by
  have hD := (norm_nonneg _).trans hβ
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg] at hβ
  have h : ‖β‖/(2*Real.pi) ≤ D/(2*Real.pi)*(1/g)^2 := by
    field_simp
    linarith only [hβ]
  have e : ((1/g)^2)^(3/2:ℝ) = (1/g)^3 := by
    rw [← Real.rpow_natCast_mul (by positivity),show ((2:ℕ):ℝ)*(3/2) = ((3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  rw [chart_norm hj]
  unfold deficit
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 3/2))
    (inv_nonneg.mpr hj.le)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),e,mul_right_comm]

theorem frozen_charge (hj : 0 < j) (hg : 0 < g) (hβ : ‖β*(g:ℂ)^2‖ ≤ D)
    (hM : deficit j D ≤ Real.exp M) {x : ℝ} (hx : 1+Real.log (1/g) ≤ x) :
    ‖(chart j β)⁻¹‖ ≤ Real.exp (M+3*x) := by
  refine (chart_poly hj hg hβ).trans ?_
  rw [Real.exp_add,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
  exact mul_le_mul hM (pow_le_pow_left₀ (by positivity)
    ((Real.log_le_iff_le_exp (by positivity)).mp (by linarith)) 3)
    (by positivity) (Real.exp_nonneg _)

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.chart
#print axioms XuGap.SeedBudget.deficit
#print axioms XuGap.SeedBudget.chart_norm
#print axioms XuGap.SeedBudget.chart_poly
#print axioms XuGap.SeedBudget.frozen_charge
