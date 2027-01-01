import ChargeLimit.Bulk.Bounds

/-! Two-sided control of the logarithmic price of eliminating the physical Pfaffian. The extra power of beta is absolute. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}

lemma pure_pos (N : ℕ+) (β : ℝ) (hc : IsCutoff c) : 0 < bosonic N β c :=
  (Minor.comparison N β hc).1.trans_le (Minor.comparison N β hc).2

lemma log_loss (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    Real.log (loss N β c) = Real.log (bosonic N β c) - Real.log (fermionic N β c) :=
  Real.log_div (pure_pos N β hc).ne' (Minor.comparison N β hc).1.ne'

lemma Estimates.loss_le (H : Estimates c) (hc : IsCutoff c) (N : ℕ+) (hb : H.threshold ≤ β) :
    Real.log (loss N β c) ≤ 2*H.K*count N + 6*Real.log β := by
  rw [log_loss N β hc]
  obtain ⟨hl,hu⟩ := H.bound N hb
  linarith only [hl,hu]

theorem two_sided (hc : IsCutoff c) :
    ∃ t K : ℝ, 1 ≤ t ∧ 0 < K ∧ ∀ (N : ℕ+) (β : ℝ), 3 ≤ N.val → t ≤ β →
      3/98 * (count N : ℝ) ≤ Real.log (loss N β c) ∧
      Real.log (loss N β c) ≤ K*count N + 6*Real.log β := by
  obtain ⟨H⟩ := pressure hc
  refine ⟨H.threshold,2*H.K,H.large,mul_pos (by norm_num) H.pos,fun N β hn hb =>
    ⟨?_,H.loss_le hc N hb⟩⟩
  have hh := Real.log_le_log (Real.exp_pos _) (Pressure.loss_lower hn β hc)
  rw [Real.log_exp,Pressure.rate] at hh
  simpa only [count,Nat.cast_pow] using hh

end ChargeLimit.Bulk
