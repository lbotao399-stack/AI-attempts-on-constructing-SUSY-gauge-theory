import ChargeLimit.GLIntegrands

/-! The fixed-lattice finite part is absolutely integrable on the cube, including its punctured neighborhood of zero. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
open Annulus (radial coord region)
variable {C D : ℝ} {P Q : Base → ℝ} {p : Base} {x y : Space}

lemma ae_pos : ∀ᵐ x : Space ∂volume, 0 < ‖x‖ := by
  rw [ae_iff]
  simp

lemma Estimates.hard_bound (hp : Estimates P C) (hx : x ∈ zone) (hn : 0 < ‖x‖) :
    |hard P x| ≤ C / ‖x‖^3 := by
  rw [hard,abs_div,abs_of_pos (pow_pos hn 4)]
  exact (div_le_div_of_nonneg_right (hp.radial (zone_safe hx hn.ne')) (by positivity)).trans_eq
    (by field_simp)

lemma Estimates.approx_bound (hp : Estimates P C) (hL : 1 ≤ L) (hx : x ∈ zone) :
    |approx P L x| ≤ C / (radius L x)^3 := by
  have hn := rad_pos (zero_lt_one.trans_le hL) x
  rw [approx,abs_div,abs_of_pos (pow_pos hn 4)]
  exact (div_le_div_of_nonneg_right (hp.radial (point_chart hL hx)) (by positivity)).trans_eq
    (by field_simp)

lemma hard_meas (hp : Regular P) : AEStronglyMeasurable (hard P) (volume.restrict zone) := by
  let S := zone ∩ {x : Space | 0 < ‖x‖}
  have he : zone =ᵐ[volume] S := by
    filter_upwards [ae_pos] with x hx
    exact propext ⟨fun h => ⟨h,hx⟩,fun h => h.1⟩
  rw [Measure.restrict_congr_set he]
  refine ContinuousOn.aestronglyMeasurable ?_
    (zone_meas.inter (measurableSet_lt measurable_const measurable_norm))
  intro x hx
  have hn : 0 < ‖x‖ := hx.2
  have h₁ := hp.cont (zone_safe hx.1 hn.ne')
  have h₂ := hp.cont (chart_axis (unit_norm hn.ne') (left_mem_Icc.mpr zero_le_one))
  have hu : ContinuousAt unitDir x := (continuousAt_id.norm.inv₀ hn.ne').smul continuousAt_id
  apply ContinuousAt.continuousWithinAt
  unfold hard gap
  exact ((h₁.comp (f:=fun t : Space => (‖t‖,(0:ℝ),unitDir t)) (by fun_prop)).sub
    (h₂.comp (f:=fun t : Space => ((0:ℝ),(0:ℝ),unitDir t)) (by fun_prop))).div
    (continuousAt_id.norm.pow 4) (pow_ne_zero 4 hn.ne')

end ChargeLimit.VectorLoop
