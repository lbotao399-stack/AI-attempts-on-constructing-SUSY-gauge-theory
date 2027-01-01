import ChargeLimit.Periodic.Pair

/-! Identification by uniqueness of the punctured limit using the exact Weyl symmetry. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
variable {f : ℂ → ℂ} {R M : ℝ} {z : ℂ}
variable {E F : ℝ → ℝ} {K H q : ℝ}

theorem Fourth.recover (he : Fourth E R K) (hr : 0 < R) (ev : ∀ t, E (-t) = E t)
    (hq : Tendsto (fun t : ℝ => E t / t^2) (𝓝[≠] 0) (𝓝 q)) :
    ∀ t : ℝ, |t| < R → |E t - t^2 * q| ≤ K * t^4 := by
  obtain ⟨a,ha⟩ := he
  have hb (t : ℝ) (ht : |t| < R) : |E t - t^2 * a| ≤ K * t^4 := by
    simpa only [ev t,add_self_div_two] using ha t ht
  have hc : Tendsto (fun t : ℝ => K*t^2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using! ((continuous_const.mul (continuous_id.pow 2) :
      Continuous (fun t : ℝ => K*t^2)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun t : ℝ => E t / t^2 - a) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ t : ℝ in 𝓝 0, |t| < R from by
        simpa using continuous_abs.continuousAt.eventually
          (gt_mem_nhds (show |(0:ℝ)| < R by simpa using hr))).filter_mono nhdsWithin_le_nhds]
      with t ht ht'
    have hp := sq_pos_of_ne_zero (show t ≠ 0 from ht)
    rw [Real.norm_eq_abs,div_sub' hp.ne',abs_div,abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr ((hb t ht').trans_eq (by ring))
  rwa [sub_eq_zero.mp (tendsto_nhds_unique (hq.sub_const a) hd)]

end ChargeLimit.VectorLoop.WindowBound
