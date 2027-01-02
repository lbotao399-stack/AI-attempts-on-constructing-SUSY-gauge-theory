import TargetLocalNoise.Variation

/-! Both integrability tests and costs follow from the joint moment. They still use one and the same measure. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {B V K : Ω → ℝ} {a : ℝ}
theorem masses (ha : 0 ≤ a) (hb : Integrable B μ) (hv : AEMeasurable V μ)
    (hk : AEMeasurable K μ) (hj : Integrable (joint B V K) μ)
    (hp : ∀ᵐ w ∂μ, 0 ≤ B w ∧ 0 ≤ V w ∧ 0 ≤ K w) :
    Integrable (total a B V K) μ ∧
    Integrable (fun w => total a B V K w * loss (K w)) μ ∧
    (∫ w, total a B V K w ∂μ) ≤ (∫ w, B w ∂μ) + a * (∫ w, joint B V K w ∂μ) ∧
    (∫ w, total a B V K w * loss (K w) ∂μ) ≤ ∫ w, joint B V K w ∂μ := by
  have h := hp.mono fun _ hw => cost_variation hw.1 hw.2.1 hw.2.2 ha
  have ht := total_measurable hb hv hk a
  have hx : AEMeasurable (fun w => loss (K w)) μ :=
    hk.mul ((aemeasurable_const.add hk).pow_const 5)
  have hs := hb.add (hj.const_mul a)
  have hi : Integrable (total a B V K) μ := by
    refine hs.mono' ht.aestronglyMeasurable ?_
    filter_upwards [h] with w hw
    rw [Real.norm_of_nonneg (show 0 ≤ total a B V K w from hw.1)]
    exact hw.2.1
  have hu : Integrable (fun w => total a B V K w * loss (K w)) μ := by
    refine hj.mono' (ht.mul hx).aestronglyMeasurable ?_
    filter_upwards [h,hp] with w hw pw
    rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ total a B V K w from hw.1) (loss_pos pw.2.2))]
    exact hw.2.2
  refine ⟨hi,hu,?_,integral_mono_ae hu hj (h.mono fun _ hw => hw.2.2)⟩
  have hle := integral_mono_ae hi hs (h.mono fun _ hw => hw.2.1)
  simpa only [Pi.add_apply,integral_add hb (hj.const_mul a),integral_const_mul] using hle

end
end TargetLocalNoise

#print axioms TargetLocalNoise.masses
