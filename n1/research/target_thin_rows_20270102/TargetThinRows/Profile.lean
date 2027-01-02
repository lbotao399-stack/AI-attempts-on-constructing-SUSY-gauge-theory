import TargetThinRows.Decay

/-! One polynomial envelope covers every intermediate depth, including the microscopic endpoint where no factor can be borrowed. -/

namespace TargetThinRows
noncomputable section
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]

namespace Chain.Rates.Schedule
variable {t : Chain E A} {r : t.Rates} (q : r.Schedule)

def envelope (s : ℕ) := r.fixed s * q.power s * q.C (s-1)

theorem env_nonneg (s : ℕ) : 0 ≤ q.envelope s :=
  mul_nonneg (mul_nonneg (r.fixed_pos _) (q.positive _).le) (zero_le_one.trans (q.one _))

theorem allowance_le (s : ℕ) : q.allowance s ≤ q.envelope s := by
  have p := (q.positive s).le
  exact (mul_le_mul_of_nonneg_left (show q.power s / 2 ≤ q.power s by linarith) (r.fixed_pos s)).trans
    (le_mul_of_one_le_right (mul_nonneg (r.fixed_pos _) p) (q.one _))

theorem at_top (s : ℕ) (x : A s) (h : t.price s x ≤ q.C (s-1)) :
    ‖(t.ascend s).toContinuousLinearMap‖ * ‖t.error s x‖ ≤
      q.envelope s * q.y s ^ (-(1:ℝ)/20) := by
  rw [neg_div, Real.rpow_neg (q.y_pos s).le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (q.positive s)).mpr
  have e : ‖(t.ascend s).toContinuousLinearMap‖ * ‖t.error s x‖ ≤
      r.fixed s * t.price s x := by simpa [down] using r.joint s 0 x
  refine (mul_le_mul_of_nonneg_right
    (e.trans (mul_le_mul_of_nonneg_left h (r.fixed_pos _))) (q.positive s).le).trans_eq ?_
  unfold envelope
  ring

theorem all_depths (s k : ℕ) (x : A (s+k)) (h : t.price (s+k) x ≤ q.C (s+k-1)) :
    ‖(t.ascend (s+k)).toContinuousLinearMap‖ * ‖t.down s k (t.error (s+k) x)‖ ≤
      q.envelope s * q.y (s+k) ^ (-(1:ℝ)/20) := by
  cases k with
  | zero => exact q.at_top s x h
  | succ k =>
    exact (q.decay s k x h).trans
      (mul_le_mul_of_nonneg_right (q.allowance_le s)
        (Real.rpow_nonneg (q.y_pos _).le _))

end Chain.Rates.Schedule

end
end TargetThinRows

#print axioms TargetThinRows.Chain.Rates.Schedule.envelope
#print axioms TargetThinRows.Chain.Rates.Schedule.env_nonneg
#print axioms TargetThinRows.Chain.Rates.Schedule.allowance_le
#print axioms TargetThinRows.Chain.Rates.Schedule.at_top
#print axioms TargetThinRows.Chain.Rates.Schedule.all_depths
