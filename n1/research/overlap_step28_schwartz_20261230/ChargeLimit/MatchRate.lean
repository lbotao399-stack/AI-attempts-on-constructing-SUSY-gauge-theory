import ChargeLimit.MatchBounds

/-! Uniform one-loop estimates for the genuine normalized Taylor coefficients and for every nonzero secant, in both sectors. -/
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


theorem quantitative (hc : IsCutoff c) :
    ∃ δ P : ℝ, 0 < δ ∧ 0 < P ∧
      ∀ᶠ β in atTop, ∀ {N : ℕ+}, balance N β < δ → ∀ A : Tree.Links N,
      |shift β c (Tree.lift A) A - gaugeForm c N A A / 2| ≤ P * balance N β * Forest.mass A ∧
      |signedShift β c (Tree.lift A) A - signedForm c N A A / 2| ≤ P * balance N β * Forest.mass A ∧
      ∀ t : ℝ, t ≠ 0 → |t| * ComplexLink.length A < δ →
        0 < pf (Tree.lift A t) ∧ 0 < Thermal.Signed.density β c (Tree.lift A t) ∧
        |rateShift β c (Tree.lift A) t - gaugeForm c N A A / 2| ≤
          P * (balance N β + |t| * ComplexLink.length A) * Forest.mass A ∧
        |signedRateShift β c (Tree.lift A) t - signedForm c N A A / 2| ≤
          P * (balance N β + |t| * ComplexLink.length A) * Forest.mass A := by
  obtain ⟨r,K,C,B,D,hr,hK,hC,hB,hD,h⟩ := uniform hc
  refine ⟨min 1 r,cost K C B D,lt_min zero_lt_one hr,cost_pos hK hC hB hD,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),h] with β hb hh
  intro N hs A
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hs
  have hp := hh ((width_small hb h1.le).trans h2.le) A
  rw [cancellation hc (zero_lt_one.trans_le hb)]
  exact ⟨hp.zero hb h2,hp.zero hb h2,fun _ ht hr' =>
    hp.probes hb h2 ht (lt_min_iff.mp hr').2⟩

end ChargeLimit.Saddle.Matching
