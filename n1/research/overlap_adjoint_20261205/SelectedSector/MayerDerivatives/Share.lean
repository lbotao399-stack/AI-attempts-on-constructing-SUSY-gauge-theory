import RatioDerivatives.Actual

/-! Allocate the entire square-root price over the positive orders and absorb the polynomial in the original Gaussian tilt. -/
namespace XuGap.MayerDerivatives
noncomputable section
open scoped BigOperators

open WickJets (priced)
open KernelJets (expense expense_one exponential absolute no_constant)
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
  {n N : ℕ} {D x P : ℝ} {f : E → ℂ}

def cost (N : ℕ) := expense N Complex.exp 0 * (N+1)

theorem one (N : ℕ) : 1 ≤ cost N := by
  exact one_le_mul_of_one_le_of_one_le (expense_one _ _ _) (by simp)

theorem polynomial (le : n ≤ N) {y : ℝ} (hy : 0 ≤ y) :
    (1+y)^n ≤ (N+1:ℝ)^n * Real.exp y := by
  have hp : 0 < (N:ℝ)+1 := by positivity
  have a : 1+y ≤ ((N:ℝ)+1)*Real.exp (y/((N:ℝ)+1)) := by
    have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y/((N:ℝ)+1))) hp.le
    rw [mul_add,mul_div_cancel₀ _ hp.ne'] at b
    linarith [Nat.cast_nonneg (α:=ℝ) N]
  have b : (n:ℝ)*(y/((N:ℝ)+1)) ≤ y := by
    rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm y]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr le).trans (le_add_of_nonneg_right zero_le_one)) hy
  apply (pow_le_pow_left₀ (by positivity) a n).trans
  rw [mul_pow,← Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr b) (by positivity)

theorem split (hx : 0 ≤ x) (small : x ≤ 1) (hp : 0 ≤ P) (hd : 0 ≤ D)
    (h : priced N u D (x^2*P) f) (hn : 1 ≤ n) (le : n ≤ N) :
    ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (fun w => f w - f u) u‖ ≤
      (D*(1+x*P)*x^(n:ℝ)⁻¹)^i := by
  intro i hi he
  rw [no_constant h.1 hi (he.trans le),mul_pow,mul_pow,mul_assoc]
  refine (h.2 i (he.trans le)).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hd _))
  have a := pow_le_pow_of_le_one (Real.rpow_nonneg hx (n:ℝ)⁻¹)
    (Real.rpow_le_one hx small (by positivity)) he
  rw [Real.rpow_inv_natCast_pow hx (by omega)] at a
  rw [show x^2*P = x*P*x by ring]
  exact mul_le_mul (KernelJets.positive_power (by positivity) hi) a hx (by positivity)

end
end XuGap.MayerDerivatives
#print axioms XuGap.MayerDerivatives.cost
#print axioms XuGap.MayerDerivatives.one
#print axioms XuGap.MayerDerivatives.polynomial
#print axioms XuGap.MayerDerivatives.split
