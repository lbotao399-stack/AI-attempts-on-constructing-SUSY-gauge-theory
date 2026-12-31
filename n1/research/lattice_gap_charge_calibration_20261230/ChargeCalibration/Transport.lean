import ChargeCalibration.Columns

namespace ChargeCalibration

/-- Uniform costs. J need not be an adaptive comparison scale. -/
structure Costs where
  L : ℝ
  ν : ℝ
  J : ℕ
  U : ℝ
  initial : ℝ
  spin : ℝ
  hL : 1 < L
  hν : 0 < ν
  hU : 1 ≤ U
  hi : 0 < initial
  hs : 0 < spin

noncomputable def Costs.loss (k : Costs) : ℝ := k.L ^ k.ν

theorem loss_gt (k : Costs) : 1 < k.loss := Real.one_lt_rpow k.hL k.hν

theorem loss_pos (k : Costs) : 0 < k.loss := zero_lt_one.trans (loss_gt k)

structure Chain (k : Costs) where
  frame : ℕ → Frame
  dir : ℕ → Direction
  step : ℕ → Transfer
  spacing : ∀ q, (frame q).r = k.L * (frame (q+1)).r
  transport : ∀ q, column (frame q) (dir q) =
    Real.sqrt k.L • step q (column (frame (q+1)) (dir (q+1)))
  start : k.initial ≤ size (frame 0)
  early : ∀ q < k.J, ‖step q‖^2 ≤ k.U
  late : ∀ q ≥ k.J, ‖step q - ContinuousLinearMap.id ℂ Plane‖ ≤ Real.sqrt k.loss - 1
  spin : ∀ q, (frame q).S^2 * (frame q).h^2 ≤ k.spin * k.loss^q

variable {k : Costs} (p : Chain k)

theorem ratio_pos (k : Costs) : 0 < k.L := zero_lt_one.trans k.hL
theorem initial_cost_pos (k : Costs) : 0 < k.U := zero_lt_one.trans_le k.hU

theorem late_cost {q : ℕ} (ht : k.J ≤ q) : ‖p.step q‖^2 ≤ k.loss := by
  have h := norm_sub_norm_le (p.step q) (ContinuousLinearMap.id ℂ Plane)
  have hb : ‖p.step q‖ ≤ Real.sqrt k.loss := by
    linarith [p.late q ht, ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := Plane)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (Real.sq_sqrt (loss_pos k).le)

theorem cumulative_size (q : ℕ) :
    k.initial ≤ k.U ^ min q k.J * k.loss ^ q * size (p.frame q) := by
  induction q with
  | zero => simpa using p.start
  | succ q ih =>
    have hU := initial_cost_pos k
    have hL := loss_pos k
    have hs := size_pos (p.frame (q+1))
    have he := one_step (ratio_pos k) (p.spacing q) (p.transport q)
    apply ih.trans
    apply (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ k.U ^ min q k.J * k.loss ^ q)).trans
    by_cases h : q < k.J
    · have hb : ‖p.step q‖^2 ≤ k.U * k.loss :=
        (p.early q h).trans (le_mul_of_one_le_right hU.le (loss_gt k).le)
      rw [min_eq_left h.le, min_eq_left h, pow_succ, pow_succ]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hs.le)
        (by positivity : 0 ≤ k.U ^ q * k.loss ^ q)).trans
      exact le_of_eq (by ring)
    · have hq := le_of_not_gt h
      rw [min_eq_right hq, min_eq_right (by omega : k.J ≤ q+1), pow_succ]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (late_cost p hq) hs.le)
        (by positivity : 0 ≤ k.U ^ k.J * k.loss ^ q)).trans
      exact le_of_eq (by ring)

end ChargeCalibration

#print axioms ChargeCalibration.loss_gt
#print axioms ChargeCalibration.loss_pos
#print axioms ChargeCalibration.ratio_pos
#print axioms ChargeCalibration.initial_cost_pos
#print axioms ChargeCalibration.late_cost
#print axioms ChargeCalibration.cumulative_size
