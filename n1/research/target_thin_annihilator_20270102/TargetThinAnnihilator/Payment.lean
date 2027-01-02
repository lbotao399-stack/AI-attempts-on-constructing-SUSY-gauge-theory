import TargetThinAnnihilator.LeafIntegral

/-! Only nonempty matching orders are needed in the error bound. Division by the factorial is retained. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
variable (f : Grass n →ₗ[ℂ] ℂ)
def coefficient (b : ℝ) (k : ℕ) : ℝ := (k.factorial:ℝ)⁻¹ * (b/2)^k

theorem coefficient_nn {b : ℝ} (hb : 0 ≤ b) (k : ℕ) :
    0 ≤ coefficient b k := by unfold coefficient; positivity

def payment (v : List n → ℝ) (s : Finset n) (b : ℝ) :=
  ∑ k ∈ Finset.range (s.card / 2), coefficient b (k+1) * tariff v s [] (k+1)

omit [Fintype n] in
theorem payment_nn {v : List n → ℝ} (hv : ∀ l, 0 ≤ v l) (s : Finset n)
    {b : ℝ} (hb : 0 ≤ b) : 0 ≤ payment v s b :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (coefficient_nn hb _) (tariff_nonneg hv _ _ _)

theorem pointwise {M : Matrix n n ℂ} {s : Finset n} (h : available M s [])
    {b : ℝ} (hb : 0 ≤ b) (hM : f ≠ 0 → ∀ i j, ‖M i j‖ ≤ b) :
    ‖f (gaussianOn M) - f 1‖ ≤ payment (fun l => ‖f (word l)‖) s b := by
  by_cases hz : f = 0
  · rw [hz, LinearMap.zero_apply, LinearMap.zero_apply, sub_zero, norm_zero]
    exact payment_nn (fun _ => norm_nonneg _) _ hb
  rw [local_difference f h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_inv, Complex.norm_natCast, coefficient, mul_assoc]
  exact mul_le_mul_of_nonneg_left (layer_bound f h hb (hM hz) (k+1)) (by positivity)

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.coefficient
#print axioms TargetThinAnnihilator.coefficient_nn
#print axioms TargetThinAnnihilator.payment
#print axioms TargetThinAnnihilator.payment_nn
#print axioms TargetThinAnnihilator.pointwise
