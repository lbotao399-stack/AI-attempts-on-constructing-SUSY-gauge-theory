import TargetVacuumContinuation.Strip

/-! A real interval determines the continuation on the full complex ball. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Set
theorem interval_unique {R a b : ℝ} {f g : ℂ → ℂ}
    (ha : 0 ≤ a) (ab : a < b) (br : b ≤ R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (h : ∀ x ∈ Icc a b, f x = g x) :
    EqOn f g (Metric.ball 0 R) := by
  have t : Tendsto Complex.ofReal (𝓝[>] a) (𝓝[≠] (a : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
    exact fun e => hx.ne' (Complex.ofReal_injective e)
  have m : (a : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    exact ab.trans_le br
  apply (hf.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd Metric.isOpen_ball) (convex_ball _ _).isPreconnected m
  apply t.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ab)]
    with x (hx : a < x) (hy : x < b)
  exact h x ⟨hx.le,hy.le⟩

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.interval_unique
