import XuGap.OriginalNativeConfigHaar944
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace XuGap
open MeasureTheory Filter Metric Topology
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Config Link linkMeasure)
noncomputable section

theorem originalNativeConfigDerivative944 {m:ℕ} (b:Link m)
    (a:ℝ→SU2) (f:Config m→ℝ) (D:ℝ→Config m→ℝ) (R:ℝ) (hR:0<R)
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
    exact originalNativeConfigLinkIntegral944 m b (a t) f
  rw [he] at hDer
  exact ⟨hi,hDer.unique (hasDerivAt_const (0:ℝ) (∫ U,f U ∂linkMeasure m))⟩

theorem originalNativeConfigInsertionIdentity944 (m:ℕ) (b:Link m):
    originalNativeLinkInsertion944 m b 1=1:=by
  funext i
  simp [originalNativeLinkInsertion944]

/-- Actual finite physical gauge source IBP on one original positive
link. Full weight W is differentiated before division. -/
theorem originalNativeConfigGaugeIBP944 {m:ℕ} (b:Link m)
    (a:ℝ→SU2) (ha:a 0=1) (f W:Config m→ℝ) (Df DW:ℝ→Config m→ℝ)
    (R:ℝ) (hR:0<R)
    (hF:∀ᶠ t in 𝓝 (0:ℝ),AEStronglyMeasurable (fun U=>
      f (originalNativeLinkInsertion944 m b (a t)*U)*W (originalNativeLinkInsertion944 m b (a t)*U)) (linkMeasure m))
    (hI:Integrable (fun U=>f (originalNativeLinkInsertion944 m b (a 0)*U)*
      W (originalNativeLinkInsertion944 m b (a 0)*U)) (linkMeasure m))
    (hD:AEStronglyMeasurable (fun U=>Df 0 U*W (originalNativeLinkInsertion944 m b (a 0)*U)+
      f (originalNativeLinkInsertion944 m b (a 0)*U)*DW 0 U) (linkMeasure m))
    (bound:Config m→ℝ)
    (hbound:∀ᵐ U ∂linkMeasure m,∀ t∈ball (0:ℝ) R,
      ‖Df t U*W (originalNativeLinkInsertion944 m b (a t)*U)+
        f (originalNativeLinkInsertion944 m b (a t)*U)*DW t U‖≤bound U)
    (hBI:Integrable bound (linkMeasure m))
    (hf:∀ᵐ U ∂linkMeasure m,∀ t∈ball (0:ℝ) R,
      HasDerivAt (fun z=>f (originalNativeLinkInsertion944 m b (a z)*U)) (Df t U) t)
    (hW:∀ᵐ U ∂linkMeasure m,∀ t∈ball (0:ℝ) R,
      HasDerivAt (fun z=>W (originalNativeLinkInsertion944 m b (a z)*U)) (DW t U) t)
    (hiF:Integrable (fun U=>Df 0 U*W U) (linkMeasure m))
    (hiW:Integrable (fun U=>f U*DW 0 U) (linkMeasure m)):
    (∫ U,Df 0 U*W U ∂linkMeasure m)=-(∫ U,f U*DW 0 U ∂linkMeasure m):=by
  have hd:∀ᵐ U ∂linkMeasure m,∀ t∈ball (0:ℝ) R,HasDerivAt
      (fun z=>f (originalNativeLinkInsertion944 m b (a z)*U)*W (originalNativeLinkInsertion944 m b (a z)*U))
      (Df t U*W (originalNativeLinkInsertion944 m b (a t)*U)+
        f (originalNativeLinkInsertion944 m b (a t)*U)*DW t U) t:=by
    filter_upwards [hf,hW] with U hu hw
    intro t ht
    exact (hu t ht).mul (hw t ht)
  obtain ⟨_,hzero⟩:=originalNativeConfigDerivative944 b a (fun U=>f U*W U)
    (fun t U=>Df t U*W (originalNativeLinkInsertion944 m b (a t)*U)+
      f (originalNativeLinkInsertion944 m b (a t)*U)*DW t U)
    R hR hF hI hD bound hbound hBI hd
  simp only [ha,originalNativeConfigInsertionIdentity944,one_mul] at hzero
  rw [integral_add hiF hiW] at hzero
  linarith

#print axioms originalNativeConfigDerivative944
#print axioms originalNativeConfigInsertionIdentity944
#print axioms originalNativeConfigGaugeIBP944
end
end XuGap
