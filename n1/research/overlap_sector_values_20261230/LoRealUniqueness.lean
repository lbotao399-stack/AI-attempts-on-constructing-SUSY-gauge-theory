import LoWeakClaim

/-!
# A scalar identity on a real diameter determines the whole disc
-/
noncomputable section
open MeasureTheory Filter Topology Set
namespace LorentzReflect

theorem uniqueness {δ : ℝ} (p : 0 < δ) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 δ)) (hg : DifferentiableOn ℂ g (Metric.ball 0 δ))
    (e : ∀ t : ℝ, |t| < δ → f t = g t) : EqOn f g (Metric.ball 0 δ) := by
  apply (hf.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd Metric.isOpen_ball) (convex_ball _ _).isPreconnected (Metric.mem_ball_self p)
  let a := fun n : ℕ => (1 / ((n:ℝ)+1))
  have lim : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have punctured : Tendsto (fun n => (a n:ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp lim
    · change (a n:ℂ) ≠ 0
      rw [← norm_pos_iff,Complex.norm_real,Real.norm_eq_abs]
      unfold a
      positivity
  apply punctured.frequently
  apply Eventually.frequently
  filter_upwards [lim (Metric.ball_mem_nhds _ p)] with n h
  apply e
  simpa [Metric.mem_ball,Real.dist_eq] using h

#print axioms LorentzReflect.uniqueness
end LorentzReflect
