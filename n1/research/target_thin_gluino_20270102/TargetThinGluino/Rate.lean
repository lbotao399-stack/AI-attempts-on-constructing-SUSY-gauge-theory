import TargetThinGluino.JointBudget
import TargetThinRows.Damping

/-! From the original step-02 decay to a physical exponential. The integer part in the exponent costs less than one unit in the prefactor. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinRows TargetThinVolume TargetThinNull

def rate : ℝ := -Real.log (511/512) / 2

theorem rate_pos : 0 < rate := by
  have h : Real.log (511/512) < 0 := Real.log_neg (by norm_num) (by norm_num)
  unfold rate
  linarith

theorem penalty_exp (r : ℕ) : penalty r ≤ 301 * Real.exp (-rate * r) := by
  refine (min_le_right _ _).trans ?_
  have h : (r:ℝ) ≤ 2 * ((r/2:ℕ):ℝ) + 2 := by
    exact_mod_cast (show r ≤ 2 * (r / 2) + 2 by omega)
  have z : -rate * (2 * ((r/2:ℕ):ℝ) + 2) ≤ -rate * r :=
    mul_le_mul_of_nonpos_left h (neg_nonpos.mpr rate_pos.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr z) (by norm_num))
  rw [show -rate * (2 * ((r/2:ℕ):ℝ) + 2) =
    ((r/2:ℕ):ℝ) * Real.log (511/512) + Real.log (511/512) by unfold rate; ring,
    Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  nlinarith [show 0 ≤ (511/512:ℝ) ^ (r / 2) by positivity]

theorem joint_price (hc : IsCutoff c) {i : Component N} {P W : Stencil N}
    (hP : ∀ u ∈ P, Tame u) (hW : ∀ u ∈ W, Tame u)
    {r : ℕ} (hd : ∀ U, wilsonWeight β c U ≠ 0 → distant i W U r)
    {A b δ y : ℝ} (ht : δ * y ≤ r)
    (hp : sumCost β c P W ≤ A * y^b * ‖vacuum N β c‖) :
    ‖expectation β c (correction i P W)‖ ≤ discount (301*A) b (rate*δ) y := by
  have hq := (div_le_iff₀ (norm_pos_iff.mpr (vacuum_ne N β hc))).mpr hp
  have hv : 0 ≤ sumCost β c P W / ‖vacuum N β c‖ :=
    div_nonneg (Finset.sum_nonneg fun _ _ => variation_nonneg _) (norm_nonneg _)
  have hr := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr rate_pos.le))
  refine (normalized hc hP hW hd).trans ?_
  refine (mul_le_mul ((penalty_exp r).trans
    (mul_le_mul_of_nonneg_left hr (by norm_num))) hq hv (by positivity)).trans_eq ?_
  unfold discount
  rw [show -(rate * δ) * y = -rate * (δ*y) by ring]
  ring

end
end TargetThinGluino

#print axioms TargetThinGluino.rate
#print axioms TargetThinGluino.rate_pos
#print axioms TargetThinGluino.penalty_exp
#print axioms TargetThinGluino.joint_price
