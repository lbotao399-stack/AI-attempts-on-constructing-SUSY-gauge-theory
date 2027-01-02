import TargetThinRows.Scale

/-! The scale y is the reciprocal spacing at each level. The one-step loss is paid before taking any limit. -/

namespace TargetThinRows
noncomputable section
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]

namespace Chain.Rates
variable {t : Chain E A} (r : t.Rates)

structure Schedule where
  y : ℕ → ℝ
  L : ℕ → ℝ
  C : ℕ → ℝ
  y_pos : ∀ s, 0 < y s
  mesh : ∀ s, y (s+1) = y s * L s
  big : ∀ s, 1 ≤ L s
  one : ∀ s, 1 ≤ C s
  cost : ∀ s, (4*C s)^30 ≤ L s
  link : ∀ s, r.ratio s ≤ C s ^ 2 / L s

namespace Schedule
variable {r : t.Rates} (q : r.Schedule)

def power (s : ℕ) := q.y s ^ ((1:ℝ)/20)

theorem positive (s : ℕ) : 0 < q.power s :=
  Real.rpow_pos_of_pos (q.y_pos _) _

theorem last (s : ℕ) :
    q.power (s+1) * r.ratio s * q.C s ≤ q.power s / 2 := by
  have h := mul_le_mul_of_nonneg_left
    (scale_absorb (q.one s) (q.big s) (q.cost s) (q.link s)) (q.positive s).le
  rw [power, q.mesh, Real.mul_rpow (q.y_pos s).le (zero_le_one.trans (q.big s))]
  unfold power at *
  linarith only [h]

theorem absorb (s : ℕ) : q.power (s+1) * r.ratio s ≤ q.power s := by
  have p := (q.positive s).le
  exact (le_mul_of_one_le_right (mul_nonneg (q.positive _).le (r.ratio_pos _))
    (q.one s)).trans ((q.last s).trans (by linarith only [p]))

theorem telescope (s k : ℕ) :
    q.power (s+k) * (∏ i ∈ Finset.range k, r.ratio (s+i)) ≤ q.power s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_left_comm, mul_comm]
    exact (mul_le_mul_of_nonneg_right (q.absorb (s+k))
      (Finset.prod_nonneg fun i (_ : i ∈ Finset.range k) => r.ratio_pos (s+i))).trans ih

end Schedule

end Chain.Rates

end
end TargetThinRows

#print axioms TargetThinRows.Chain.Rates.Schedule
#print axioms TargetThinRows.Chain.Rates.Schedule.power
#print axioms TargetThinRows.Chain.Rates.Schedule.positive
#print axioms TargetThinRows.Chain.Rates.Schedule.last
#print axioms TargetThinRows.Chain.Rates.Schedule.absorb
#print axioms TargetThinRows.Chain.Rates.Schedule.telescope
