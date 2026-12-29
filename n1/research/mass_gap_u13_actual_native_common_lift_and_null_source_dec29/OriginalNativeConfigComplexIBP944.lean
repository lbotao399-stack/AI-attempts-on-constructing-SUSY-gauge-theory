import XuGap.OriginalNativeConfigIBP944

namespace XuGap
open MeasureTheory Filter Metric Topology
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Config Link linkMeasure)
noncomputable section

/-- Actual complex signed spectator derivative on original physical
configuration space. The real gauge weight multiplies the complex
word, and all derivative rows retain the complex phase. -/
theorem originalNativeConfigComplexDerivative944 {m:ℕ} (b:Link m)
    (a:ℝ→SU2) (f:Config m→ℂ) (D:ℝ→Config m→ℂ) (R:ℝ) (hR:0<R)
    (hF:∀ᶠ t in 𝓝 (0:ℝ),AEStronglyMeasurable
      (fun U=>f (originalNativeLinkInsertion944 m b (a t)*U)) (linkMeasure m))
    (hI:Integrable (fun U=>f (originalNativeLinkInsertion944 m b (a 0)*U)) (linkMeasure m))
    (hD:AEStronglyMeasurable (D 0) (linkMeasure m))
    (bound:Config m→ℝ)
    (hbound:∀ᵐ U ∂linkMeasure m,∀ t∈ball (0:ℝ) R,‖D t U‖≤bound U)
    (hBI:Integrable bound (linkMeasure m))
    (hd:∀ᵐ U ∂linkMeasure m,∀ t∈ball (0:ℝ) R,HasDerivAt
      (fun z=>f (originalNativeLinkInsertion944 m b (a z)*U)) (D t U) t):
    Integrable (D 0) (linkMeasure m) ∧ (∫ U,D 0 U ∂linkMeasure m)=0:=by
  obtain ⟨hi,hDer⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=linkMeasure m) (F:=fun t U=>f (originalNativeLinkInsertion944 m b (a t)*U))
    (x₀:=0) hR hF hI hD hbound hBI hd
  have he:(fun t:ℝ=>∫ U,f (originalNativeLinkInsertion944 m b (a t)*U) ∂linkMeasure m)=
      (fun _=>∫ U,f U ∂linkMeasure m):=by
    funext t
    letI:=originalNativeConfigHaarLeft944 m
    exact integral_mul_left_eq_self f _
  rw [he] at hDer
  exact ⟨hi,hDer.unique (hasDerivAt_const (0:ℝ) (∫ U,f U ∂linkMeasure m))⟩

theorem originalNativeConfigComplexGaugeIBP944 {m:ℕ} (b:Link m)
    (a:ℝ→SU2) (ha:a 0=1) (f:Config m→ℂ) (W:Config m→ℝ)
    (Df:ℝ→Config m→ℂ) (DW:ℝ→Config m→ℝ) (R:ℝ) (hR:0<R)
    (hF:∀ᶠ t in 𝓝 (0:ℝ),AEStronglyMeasurable (fun U=>
      W (originalNativeLinkInsertion944 m b (a t)*U) • f (originalNativeLinkInsertion944 m b (a t)*U)) (linkMeasure m))
    (hI:Integrable (fun U=>W (originalNativeLinkInsertion944 m b (a 0)*U) •
      f (originalNativeLinkInsertion944 m b (a 0)*U)) (linkMeasure m))
    (hD:AEStronglyMeasurable (fun U=>W (originalNativeLinkInsertion944 m b (a 0)*U) • Df 0 U+
      DW 0 U • f (originalNativeLinkInsertion944 m b (a 0)*U)) (linkMeasure m))
    (bound:Config m→ℝ)
    (hbound:∀ᵐ U ∂linkMeasure m,∀ t∈ball (0:ℝ) R,
      ‖W (originalNativeLinkInsertion944 m b (a t)*U) • Df t U+
        DW t U • f (originalNativeLinkInsertion944 m b (a t)*U)‖≤bound U)
    (hBI:Integrable bound (linkMeasure m))
    (hf:∀ᵐ U ∂linkMeasure m,∀ t∈ball (0:ℝ) R,
      HasDerivAt (fun z=>f (originalNativeLinkInsertion944 m b (a z)*U)) (Df t U) t)
    (hW:∀ᵐ U ∂linkMeasure m,∀ t∈ball (0:ℝ) R,
      HasDerivAt (fun z=>W (originalNativeLinkInsertion944 m b (a z)*U)) (DW t U) t)
    (hiF:Integrable (fun U=>W U • Df 0 U) (linkMeasure m))
    (hiW:Integrable (fun U=>DW 0 U • f U) (linkMeasure m)):
    (∫ U,W U • Df 0 U ∂linkMeasure m)=-(∫ U,DW 0 U • f U ∂linkMeasure m):=by
  have hd:∀ᵐ U ∂linkMeasure m,∀ t∈ball (0:ℝ) R,HasDerivAt
      (fun z=>W (originalNativeLinkInsertion944 m b (a z)*U) • f (originalNativeLinkInsertion944 m b (a z)*U))
      (W (originalNativeLinkInsertion944 m b (a t)*U) • Df t U+
        DW t U • f (originalNativeLinkInsertion944 m b (a t)*U)) t:=by
    filter_upwards [hf,hW] with U hu hw
    intro t ht
    simpa [add_comm] using (hw t ht).smul (hu t ht)
  obtain ⟨_,hzero⟩:=originalNativeConfigComplexDerivative944 b a (fun U=>W U • f U)
    (fun t U=>W (originalNativeLinkInsertion944 m b (a t)*U) • Df t U+
      DW t U • f (originalNativeLinkInsertion944 m b (a t)*U))
    R hR hF hI hD bound hbound hBI hd
  simp only [ha,originalNativeConfigInsertionIdentity944,one_mul] at hzero
  rw [integral_add hiF hiW] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

#print axioms originalNativeConfigComplexDerivative944
#print axioms originalNativeConfigComplexGaugeIBP944
end
end XuGap
