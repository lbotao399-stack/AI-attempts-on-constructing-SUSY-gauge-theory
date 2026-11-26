-- SPDX-License-Identifier: Apache-2.0
import YM.TraceExtension.LogScaling

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Filter TraceExtension
open scoped Topology

/-- Two lengths on the same scalar reading, with the October normalization. -/
theorem normalized_trace_ratio (reading : ℝ → ℝ) {A : ℝ} (hA : A ≠ 0)
    (short : Tendsto (fun r : ℝ => Zlog r * reading r⁻¹) atTop (𝓝 A))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r : ℝ => reading (t/r) / reading r⁻¹) atTop (𝓝 (t⁻¹ ^ 8)) := by
  have scale : Tendsto (fun r : ℝ => r/t) atTop atTop := tendsto_id.atTop_div_const ht
  have ratio := ((zlog_shift t ht).mul (short.comp scale)).div short hA
  rw [mul_div_cancel_right₀ _ hA] at ratio
  apply ratio.congr'
  filter_upwards [scale.eventually (eventually_gt_atTop (1 : ℝ)),
    eventually_gt_atTop (1 : ℝ), short.eventually_ne hA] with r hr hp nonzero
  change 1 < r/t at hr
  change Zlog r * reading r⁻¹ ≠ 0 at nonzero
  change (Zlog r / Zlog (r/t) * (Zlog (r/t) * reading (r/t)⁻¹)) /
    (Zlog r * reading r⁻¹) = _
  rw [inv_div]
  field_simp [(Zlog_pos hp).ne', (Zlog_pos hr).ne', (mul_ne_zero_iff.mp nonzero).2]

/-- Applies directly to the centered trace of the submitted final witness. -/
theorem selected_trace_heat_ratio {G : Gauge} {C : Family G} {o : Extraction.Order}
    {S : Table C.book} {F : Spec.Final C o S} {A : ℝ}
    (hA : 0 < A) (short : EuclideanAsymptotic F A) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r : ℝ => (euclidean F (t/r)).re / (euclidean F r⁻¹).re)
      atTop (𝓝 (t⁻¹ ^ 8)) :=
  normalized_trace_ratio (fun s => (euclidean F s).re) hA.ne' (reciprocal short) ht

end YM.OctoberReview
#print axioms YM.OctoberReview.normalized_trace_ratio
#print axioms YM.OctoberReview.selected_trace_heat_ratio
