import TargetReconstruction.Energy.Slope.Rate

/-! Port to Lean 4.32 of `n1/research/overlap_real_slopes_20261231/RealSlopes/Secants.lean` (#2558, Guo Shaoyang).

 Recover a scalar in the real secant band from a smooth composite, without differentiating the inner function. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

theorem secant {a b x t D : ℝ} (ha : 0 < a) (ht : x < t) {B q : ℝ → ℝ}
    (rate : ∀ y ∈ Ioc x t, a*(y-x) ≤ B y-B x ∧ B y-B x ≤ b*(y-x))
    (hq : DifferentiableAt ℝ q (B x)) (hd : HasDerivAt (fun y => q (B y)) D x) :
    ∃ v ∈ Icc a b, D = v * deriv q (B x) := by
  let y (n : ℕ) := x + (t-x) * (1 / ((n:ℝ)+1))
  have hy (n : ℕ) : y n ∈ Ioc x t := by
    have k : 0 < 1 / ((n:ℝ)+1) := by positivity
    have u : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    exact ⟨lt_add_of_pos_right _ (mul_pos (sub_pos.mpr ht) k),
      by unfold y; nlinarith [mul_le_of_le_one_right (sub_nonneg.mpr ht.le) u]⟩
  have ty : Tendsto y atTop (𝓝 x) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := x)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (t-x))
  have inc (n : ℕ) : B x < B (y n) :=
    sub_pos.mp ((mul_pos ha (sub_pos.mpr (hy n).1)).trans_le (rate _ (hy n)).1)
  have tb : Tendsto (fun n => B (y n)) atTop (𝓝 (B x)) := by
    have up : Tendsto (fun n => B x + b * (y n - x)) atTop (𝓝 (B x)) := by
      simpa using ((ty.sub_const x).const_mul b).const_add (B x)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := B x))
      up (fun n => (inc n).le) (fun n => by dsimp; linarith [(rate _ (hy n)).2])
  have slope_mem (n : ℕ) : slope B x (y n) ∈ Icc a b := by
    rw [slope_def_field, mem_Icc, le_div_iff₀ (sub_pos.mpr (hy n).1),
      div_le_iff₀ (sub_pos.mpr (hy n).1)]
    exact rate _ (hy n)
  obtain ⟨v,hv,c,hc,tc⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => slope B x (y n)) slope_mem
  have yt : Tendsto y atTop (𝓝[≠] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨ty, .of_forall fun n => (hy n).1.ne'⟩
  have bt : Tendsto (fun n => B (y n)) atTop (𝓝[≠] (B x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tb, .of_forall fun n => (inc n).ne'⟩
  have tg := ((hasDerivAt_iff_tendsto_slope.mp hq.hasDerivAt).comp bt).comp hc.tendsto_atTop
  have tw := ((hasDerivAt_iff_tendsto_slope.mp hd).comp yt).comp hc.tendsto_atTop
  refine ⟨v,hv,tendsto_nhds_unique tw ((tc.mul tg).congr fun j => ?_)⟩
  simp only [Function.comp_apply, slope_def_field]
  have hn := (sub_pos.mpr (inc (c j))).ne'
  have hp := (sub_pos.mpr (hy (c j)).1).ne'
  field_simp

end RealSlopes
