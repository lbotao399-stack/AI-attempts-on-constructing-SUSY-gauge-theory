import TargetThinRows.Profile

/-! The cost of changing basis up to the cutoff follows by multiplication of the one-step constants on exactly the same path. -/

namespace TargetThinRows
noncomputable section
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]

namespace Chain.Rates.Schedule
variable {t : Chain E A} {r : t.Rates} (q : r.Schedule)

theorem ascending {b : ℝ} (hb : 0 ≤ b) (unit : 1 ≤ q.y 0)
    (step : ∀ i, r.a i ≤ q.L i ^ b) (n : ℕ) :
    ‖(t.ascend n).toContinuousLinearMap‖ ≤ q.y n ^ b := by
  induction n with
  | zero =>
    refine le_trans ?_ (Real.one_le_rpow unit hb)
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]
      exact le_rfl
  | succ n ih =>
    have e := r.raise_norm n 1
    rw [Finset.prod_range_one, Nat.add_zero] at e
    rw [q.mesh, Real.mul_rpow (q.y_pos _).le (zero_le_one.trans (q.big _))]
    exact e.trans (mul_le_mul ih (step _) (r.apos _) (Real.rpow_nonneg (q.y_pos _).le _))

theorem local_cost (s : ℕ) : q.C s ≤ q.L s := by
  have one := q.one s
  have h : 1 ≤ 4*q.C s := by linarith
  exact le_trans (show q.C s ≤ 4*q.C s by linarith)
    ((le_self_pow₀ h (by decide : (30:ℕ) ≠ 0)).trans (q.cost _))

theorem columns {w : ℝ} (hw : 3 ≤ w) (unit : 1 ≤ q.y 0)
    (step : ∀ i, r.a i ≤ q.C i * q.L i ^ (w - 4)) (n : ℕ) :
    ‖(t.ascend n).toContinuousLinearMap‖ ≤ q.y n ^ (w-3) := by
  apply q.ascending (sub_nonneg.mpr hw) unit _ n
  intro i
  have l := zero_lt_one.trans_le (q.big i)
  refine (step i).trans ((mul_le_mul_of_nonneg_right (q.local_cost i)
    (Real.rpow_nonneg l.le _)).trans_eq ?_)
  rw [mul_comm,← Real.rpow_add_one l.ne']
  ring_nf

end Chain.Rates.Schedule

end
end TargetThinRows

#print axioms TargetThinRows.Chain.Rates.Schedule.ascending
#print axioms TargetThinRows.Chain.Rates.Schedule.local_cost
#print axioms TargetThinRows.Chain.Rates.Schedule.columns
