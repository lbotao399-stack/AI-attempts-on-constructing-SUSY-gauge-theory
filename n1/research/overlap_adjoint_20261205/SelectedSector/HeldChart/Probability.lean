import HeldChart.Haar

/-! Push the chart law onto the original translated link. This is an equality of measures for arbitrary measurable tests on the protected chart. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set
open scoped ENNReal

theorem right (V : SU2) (f : SU2 → ℝ≥0∞) (h : Measurable f) :
    (∫⁻ U, f (U * V) ∂gaugeHaar) = ∫⁻ U, f U ∂gaugeHaar := by
  have m : Measurable (fun U => f (U * V)) := h.comp (measurable_id.mul measurable_const)
  rw [← invert _ m]
  have e (U : SU2) : f (U⁻¹ * V) = f (V⁻¹ * U)⁻¹ := by rw [_root_.mul_inv_rev,inv_inv]
  simp_rw [e]
  exact (lintegral_mul_left_eq_self (fun U => f U⁻¹) V⁻¹).trans (invert f h)

theorem right_image (V : SU2) {s : Set SU2} (h : MeasurableSet s) :
    gaugeHaar ((fun U => U * V) '' s) = gaugeHaar s := by
  have e : (fun U => U * V) '' s = (fun U => U * V⁻¹) ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,mul_inv_cancel_right]
    · intro h
      exact ⟨_,h,inv_mul_cancel_right x V⟩
  rw [e,← lintegral_indicator_one (h.preimage (show Measurable (fun U => U * V⁻¹) from
    measurable_id.mul measurable_const)),← lintegral_indicator_one h]
  refine (lintegral_congr (g := fun U => s.indicator (1 : SU2 → ℝ≥0∞) (U * V⁻¹)) ?_).trans
    (right V⁻¹ _ (measurable_const.indicator h))
  intro U
  by_cases a : U * V⁻¹ ∈ s
  · rw [indicator_of_mem a,indicator_of_mem (show U ∈ (fun W => W * V⁻¹) ⁻¹' s from a)]
    rfl
  · rw [indicator_of_notMem a,indicator_of_notMem (show U ∉ (fun W => W * V⁻¹) ⁻¹' s from a)]

theorem push (V : SU2) {s : Set (Fin 3 → ℝ)}
    (p : ∀ x ∈ s, admissible x) (hs : MeasurableSet s) :
    MeasurePreserving (fun x => link x * V)
      ((volume.restrict s).withDensity (fun x => ENNReal.ofReal (density x)))
      (gaugeHaar.restrict ((fun x => link x * V) '' s)) := by
  let f := fun x => link x * V
  have m : Measurable f := continuous_link.measurable.mul measurable_const
  refine ⟨m,?_⟩
  ext t ht
  have a : MeasurableSet (f ⁻¹' t ∩ s) := (ht.preimage m).inter hs
  have q : ∀ x ∈ f ⁻¹' t ∩ s, admissible x := fun x hx => p x hx.2
  have e : t ∩ f '' s = (fun U => U * V) '' (link '' (f ⁻¹' t ∩ s)) := by
    rw [Set.image_image]
    exact (Set.image_preimage_inter f s t).symm
  change Measure.map f _ t = gaugeHaar.restrict (f '' s) t
  rw [Measure.map_apply m ht,withDensity_apply _ (ht.preimage m),
    Measure.restrict_restrict (ht.preimage m), Measure.restrict_apply ht, e,
    right_image V (image_measurable q a),haar_image q a]

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.right
#print axioms XuGap.HeldChart.right_image
#print axioms XuGap.HeldChart.push
