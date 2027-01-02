import TargetThinAnnihilator.Capacity

/-! A positive majorant over ordered, distinct generators. The function charged at a leaf may be the absolute value of the original raw reading. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
variable (f : Grass n →ₗ[ℂ] ℂ)
def tariff (v : List n → ℝ) (s : Finset n) (P : List n) : ℕ → ℝ
  | 0 => v P
  | k+1 => ∑ i ∈ s, ∑ j ∈ s.erase i, tariff v ((s.erase i).erase j) (P ++ [i,j]) k

omit [Fintype n] in
theorem tariff_nonneg {v : List n → ℝ} (hv : ∀ l, 0 ≤ v l) (s : Finset n) (P : List n)
    (k : ℕ) : 0 ≤ tariff v s P k := by
  induction k generalizing s P with
  | zero => exact hv P
  | succ k ih =>
    rw [tariff]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ih _ _

theorem layer_bound {M : Matrix n n ℂ} {s : Finset n} {P : List n}
    (h : available M s P) {b : ℝ} (hb : 0 ≤ b) (hM : ∀ i j, ‖M i j‖ ≤ b)
    (k : ℕ) : ‖layer f M P k‖ ≤
    (b/2)^k * tariff (fun l => ‖f (word l)‖) s P k := by
  induction k generalizing s P with
  | zero => simp [layer_zero, tariff]
  | succ k ih =>
    rw [remaining f h, tariff, Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, norm_div, Complex.norm_ofNat, pow_succ', mul_assoc]
    exact mul_le_mul (div_le_div_of_nonneg_right (hM i j) (by norm_num))
      (ih (available_next h i j)) (norm_nonneg _) (by positivity)

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.tariff
#print axioms TargetThinAnnihilator.tariff_nonneg
#print axioms TargetThinAnnihilator.layer_bound
