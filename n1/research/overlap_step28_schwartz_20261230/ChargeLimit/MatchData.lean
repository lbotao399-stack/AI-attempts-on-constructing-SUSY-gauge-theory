import ChargeLimit.MatchCost
import ChargeLimit.MatchError

/-! Packaging the two physical estimates on one common neighborhood. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle.Matching

open Gibbs (m m_pos)
open Fluctuation (shift signedShift rateShift signedRateShift gaugeForm signedForm pf)
open Laplace.Probe (extent m_one length_le)
open Chart.Coordinates (total_small total_nonneg)
open ComplexLink (length_norm length_scale length_sq length_nonneg)
variable {N : ℕ+} {β r R δ a s t u C K B : ℝ} {c : SU2 → ℝ} {A : Tree.Links N}


structure Outer (β : ℝ) (c : SU2 → ℝ) (A : Tree.Links N) (r K C D : ℝ) : Prop where
  bounds : ∀ t : ℝ, t ≠ 0 → |t| * ComplexLink.length A < r →
    0 < pf (Tree.lift A t) ∧ 0 < Thermal.Signed.density β c (Tree.lift A t) ∧
    |signed β c A t| ≤ K * errorScale N β / t^2 +
      C * (|t| * ComplexLink.length A) * ComplexLink.length A ^2 ∧
    |gauge β c A t - signed β c A t| ≤
      D * (|t| * ComplexLink.length A) * ComplexLink.length A ^2

structure Data (β : ℝ) (c : SU2 → ℝ) (A : Tree.Links N) (r K C B D : ℝ) : Prop where
  pair : Pair (signed β c A) (drift β c A) (m N) (ComplexLink.length A) (errorScale N β) r K C B
  outer : Outer β c A r K C D
  extra : 0 < D

variable {D : ℝ}

lemma join (hβ : 1 ≤ β) (hk : 0 < K) (hc : 0 < C) (hb : 0 < B) (hd : 0 < D)
    (o : Outer β c A r K C D)
    (h : ∀ t : ℝ, t ≠ 0 → |t| * extent A < r →
      |rateShift β c (Tree.lift A) t - shift β c (Tree.lift A) A| ≤ B * extent A^3 * |t|) :
    Data β c A r K C (D+B) D := by
  refine ⟨⟨m_one N,length_nonneg _,(scale_pos N hβ).le,hk,hc,add_pos hd hb,?_,
    fun t ht hx => (o.bounds t ht hx).2.2.1⟩,o,hd⟩
  intro t ht hx
  change |t| * extent A < r at hx
  have hu := (mul_le_mul_of_nonneg_left (length_le A) (abs_nonneg t)).trans_lt hx
  have hh := (o.bounds t ht hu).2.2.2
  have he : |gauge β c A t - drift β c A| ≤ B * extent A^3 * |t| := by
    rw [gauge,drift,sub_sub_sub_cancel_right]
    exact h t ht hx
  have hf := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (length_nonneg A) (length_le A) 3) hd.le) (abs_nonneg t)
  change _ ≤ (D+B) * extent A ^ 3 * |t|
  rw [abs_le] at he hh ⊢
  constructor <;> linarith only [he,hh,hf]

lemma volume (ha : 0 < a) (hb : 1 ≤ β) (hw : width N β ≤ Real.sqrt a) :
    (m N:ℝ) ≤ β * a := by
  have hβ := zero_lt_one.trans_le hb
  have ht := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (width_pos N hb).le hw 2) hβ.le
  rw [width_sq N hb,Real.sq_sqrt ha.le] at ht
  linarith only [ht,Real.log_nonneg hb]

end ChargeLimit.Saddle.Matching
