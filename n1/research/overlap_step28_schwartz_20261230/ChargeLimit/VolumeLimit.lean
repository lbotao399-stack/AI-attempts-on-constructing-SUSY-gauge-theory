import ChargeLimit.VolumePartition

/-! At arbitrary varying period the log of peak divided by the actual density costs three halves per free link per log β. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

theorem entropy_limit (hc : IsCutoff c) : ∃ ε : ℝ, 0 < ε ∧
    ∀ {ι : Type} {l : Filter ι} {B : ι → ℝ} {n : ι → ℕ+}
      (U : (i : ι) → GaugeField (n i)), Tendsto B l atTop →
      (∀ᶠ i in l, linkSq chord (U i) < ε) →
      Tendsto (fun i => (Real.log (peak (B i) hc (U i)) -
        Real.log (TreeHaar.density (B i) c (U i))) / ((m (n i):ℝ) * Real.log (B i)))
        l (𝓝 (3/2)) := by
  obtain ⟨ε,K,he,_,h⟩ := entropy hc
  refine ⟨ε,he,?_⟩
  intro ι l B n U hb hu
  have hl := Real.tendsto_log_atTop.comp hb
  have ht : Tendsto (fun i => K / Real.log (B i)) l (𝓝 0) := tendsto_const_nhds.div_atTop hl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hb.eventually h,hu,hl.eventually (eventually_gt_atTop 0)] with i hi hU hp
  change 0 < Real.log (B i) at hp
  rw [Real.norm_eq_abs,le_div_iff₀ hp,← abs_of_pos hp,← abs_mul,abs_of_pos hp,
    sub_mul,div_mul_eq_div_div,div_mul_cancel₀ _ hp.ne']
  exact (hi _ hU).2.2

end ChargeLimit.Gibbs
