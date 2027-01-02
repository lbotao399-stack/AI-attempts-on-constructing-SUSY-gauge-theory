import TargetThinRows.Schedule

/-! Single-row comparison at the last link and simultaneous decay after transporting back to a fixed reading level. -/

namespace TargetThinRows
noncomputable section
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]

namespace Chain.Rates.Schedule
variable {t : Chain E A} {r : t.Rates} (q : r.Schedule)

theorem close (s : ℕ) (x : A (s+1)) (h : t.price (s+1) x ≤ q.C s) :
    ‖t.read (s+1) x - t.effective (s+1) x‖ ≤ q.L s ^ (-(9:ℝ)/10) := by
  exact (r.comparison s x).trans ((mul_le_mul_of_nonneg_left h
    (mul_nonneg (by norm_num) (r.ratio_pos s))).trans
      (scale_gap (q.one s) (q.big s) (q.cost s) (q.link s)))

theorem marked (s k : ℕ) (x : A (s+k+1)) (h : t.price (s+k+1) x ≤ q.C (s+k)) :
    q.power (s+k+1) * ((∏ i ∈ Finset.range (k+1), r.ratio (s+i)) *
      t.price (s+k+1) x) ≤ q.power s / 2 := by
  rw [Finset.prod_range_succ]
  have a := q.last (s+k)
  have b := mul_le_mul_of_nonneg_left h (mul_nonneg (q.positive (s+k+1)).le (r.ratio_pos (s+k)))
  have g := mul_le_mul_of_nonneg_right (b.trans a)
    (show 0 ≤ ∏ i ∈ Finset.range k, r.ratio (s+i) from
      Finset.prod_nonneg fun _ _ => r.ratio_pos _)
  linarith only [g,q.telescope s k]

def allowance (s : ℕ) := r.fixed s * (q.power s / 2)

theorem allowance_nonneg (s : ℕ) : 0 ≤ q.allowance s :=
  mul_nonneg (r.fixed_pos _) (half_pos (q.positive s)).le

theorem decay (s k : ℕ) (x : A (s+k+1)) (h : t.price (s+k+1) x ≤ q.C (s+k)) :
    ‖(t.ascend (s+k+1)).toContinuousLinearMap‖ *
      ‖t.down s (k+1) (t.error (s+k+1) x)‖ ≤
      q.allowance s * q.y (s+k+1) ^ (-(1:ℝ)/20) := by
  have hy := q.y_pos (s+k+1)
  rw [neg_div,Real.rpow_neg hy.le,← div_eq_mul_inv]
  apply (le_div_iff₀ (q.positive (s+k+1))).mpr
  refine (mul_le_mul_of_nonneg_right (r.joint s (k+1) x)
    (q.positive (s+k+1)).le).trans ?_
  rw [mul_assoc, mul_comm _ (q.power _)]
  exact mul_le_mul_of_nonneg_left (q.marked s k x h) (r.fixed_pos s)

end Chain.Rates.Schedule

end
end TargetThinRows

#print axioms TargetThinRows.Chain.Rates.Schedule.close
#print axioms TargetThinRows.Chain.Rates.Schedule.marked
#print axioms TargetThinRows.Chain.Rates.Schedule.allowance
#print axioms TargetThinRows.Chain.Rates.Schedule.allowance_nonneg
#print axioms TargetThinRows.Chain.Rates.Schedule.decay
