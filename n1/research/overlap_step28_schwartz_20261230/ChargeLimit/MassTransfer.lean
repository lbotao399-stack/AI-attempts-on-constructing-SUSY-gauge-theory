import ChargeLimit.MassWindow

/-! For t ≥ 1/(bN) the decrease in the insertion prices can be
paid for by the ratio gap from the reference window. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact ChargeLimit.Finite MeasureTheory Filter
open scoped Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}
open Pressure

def penalty (k : ℕ) := ((max 1 (coefficient k)⁻¹)^2)^k * Real.exp (3/98)

lemma penalty_pos (k : ℕ) : 0 < penalty k := by unfold penalty; positivity

lemma rescale_bill (N : ℕ+) (hk : 0 < k) (Z : MatrixZ) (l : Fin k → Paper.Field)
    {t : ℝ} (ht : 0 < t) :
    bill (N:ℝ) Z l ≤ ((max 1 (coefficient k)⁻¹)^2)^k *
      (Real.exp ((t^2)^2 * rate N) * bill t⁻¹ Z l) := by
  have hp := coefficient_pos hk
  have he : (N:ℝ) ≤ max 1 (coefficient k)⁻¹ * (coefficient k * (N:ℝ)) := by
    rw [← mul_assoc]
    apply le_mul_of_one_le_left (by positivity)
    exact (inv_le_iff_one_le_mul₀ hp).mp (le_max_right _ _)
  refine (bill_le (by positivity) (le_max_left _ _) (by positivity) he Z l).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  obtain ⟨d,hd,hx,hy⟩ := slope N hk ht
  rw [← hy]
  exact bill_le (by positivity) hd (by positivity) hx Z l

lemma window_gap (hN : 3 ≤ N.val) (β : ℝ) (hc : IsCutoff c)
    {b t : ℝ} (hb : 1 ≤ b) (ht : t ≤ 1) (h : (b*(N:ℝ))⁻¹ ≤ t) :
    ratio N β c (window N b) * Real.exp ((t^2)^2 * rate N) ≤
      Real.exp (3/98) * ratio N β c (t^2) := by
  have hp := (in_window N hb).1
  have hg := ratio_gap hN β hc (sq_nonneg _) (pow_le_pow_left₀ hp.le h 2)
    (allowed (hp.trans_le h) ht).2
  rw [sub_mul,Real.exp_sub,← mul_div_assoc,div_le_iff₀ (Real.exp_pos _)] at hg
  refine hg.trans ?_
  rw [mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (window_rate N hb))
    (zero_le_one.trans (range_ratio N β hc (allowed (hp.trans_le h) ht)).1)

end ChargeLimit.MassBound
