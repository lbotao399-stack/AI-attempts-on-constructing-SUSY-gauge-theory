import Recon.Stmt.Family

/-! # The node `NoZero`: a zero of an analytic function makes its logarithmic derivative not integrable

`log r` tends to `-∞` at a zero and has the derivative `logDeriv r`; so `logDeriv r` is not integrable on the interval,
also when the zero is an end. -/

noncomputable section
open MeasureTheory Filter Set Topology Asymptotics

namespace Recon.Family

theorem noZero : NoZero := by
  intro lo hi r lt an nn ex int x hx
  refine lt_of_le_of_ne (nn x hx) fun h0 => ?_
  have ne : ∀ᶠ y in 𝓝[≠] x, r y ≠ 0 := by
    rcases (an x hx).eventually_eq_zero_or_eventually_ne_zero with h | h
    · obtain ⟨z, hz, hz'⟩ := ex
      exact absurd (an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc hx h hz) hz'
    · exact h
  have an' : ∀ᶠ y in 𝓝[≠] x, AnalyticAt ℝ r y := (an x hx).eventually_analyticAt.filter_mono nhdsWithin_le_nhds
  have le : 𝓝[uIcc lo hi \ {x}] x ≤ 𝓝[≠] x := nhdsWithin_mono _ fun y hy => hy.2
  have r0 : Tendsto r (𝓝[≠] x) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ne⟩
    have := (an x hx).continuousAt.tendsto
    rw [← h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine not_intervalIntegrable_of_tendsto_norm_atTop_of_deriv_isBigO_within_diff_singleton (f := fun y => Real.log (r y)) (g := logDeriv r) lt.ne
    (by rwa [uIcc_of_le lt.le]) ?_ ?_ ?_ ((intervalIntegrable_iff_integrableOn_Icc_of_le lt.le).2 int)
  · filter_upwards [le ne, le an'] with y h1 h2 using h2.differentiableAt.log h1
  · exact (tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp r0)).mono_left le
  · refine EventuallyEq.isBigO ?_
    filter_upwards [le ne, le an'] with y h1 h2
    exact (h2.differentiableAt.hasDerivAt.log h1).deriv

example : NoZero := noZero

end Recon.Family
#print axioms Recon.Family.noZero
