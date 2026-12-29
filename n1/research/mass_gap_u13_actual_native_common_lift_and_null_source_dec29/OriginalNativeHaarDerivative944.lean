import XuGap.OriginalNativeBondCoordinateMeas944
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral

/-! Literal original gauge integration by parts: the full differentiated
weight, not an independently bounded log derivative. Left group curve
in the actual native SU2 and dominated derivative hypotheses, with no
change of pressure or microscopic measure. -/
namespace XuGap
open MeasureTheory Filter Metric Topology
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
noncomputable section

theorem originalNativeHaarDerivative944
    (a:ℝ→SU2) (f:SU2→ℝ) (D:ℝ→SU2→ℝ) (R:ℝ) (hR:0<R)
    (hF:∀ᶠ t in 𝓝 (0:ℝ),AEStronglyMeasurable (fun u=>f (a t*u)) gaugeHaar)
    (hI:Integrable (fun u=>f (a 0*u)) gaugeHaar)
    (hD:AEStronglyMeasurable (D 0) gaugeHaar)
    (bound:SU2→ℝ)
    (hbound:∀ᵐ u ∂gaugeHaar,∀ t∈ball (0:ℝ) R,‖D t u‖≤bound u)
    (hBI:Integrable bound gaugeHaar)
    (hd:∀ᵐ u ∂gaugeHaar,∀ t∈ball (0:ℝ) R,HasDerivAt (fun z=>f (a z*u)) (D t u) t):
    Integrable (D 0) gaugeHaar ∧ (∫ u,D 0 u ∂gaugeHaar)=0:=by
  obtain ⟨hi,hDer⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=gaugeHaar) (F:=fun t u=>f (a t*u)) (x₀:=0) hR hF hI hD hbound hBI hd
  have he: (fun t:ℝ=>∫ u,f (a t*u) ∂gaugeHaar)=(fun _=>∫ u,f u ∂gaugeHaar):=by
    funext t
    exact integral_mul_left_eq_self f (a t)
  rw [he] at hDer
  refine ⟨hi,hDer.unique ?_⟩
  exact hasDerivAt_const (0:ℝ) (∫ u,f u ∂gaugeHaar)

/-- This is the actual weighted gauge row. Differentiation is of the
whole density times spectator; after product rule the differentiated
weight stays as a numerator. -/
theorem originalNativeHaarIBP944
    (a:ℝ→SU2) (ha:a 0=1) (f W:SU2→ℝ) (Df DW:ℝ→SU2→ℝ)
    (R:ℝ) (hR:0<R)
    (hF:∀ᶠ t in 𝓝 (0:ℝ),AEStronglyMeasurable (fun u=>f (a t*u)*W (a t*u)) gaugeHaar)
    (hI:Integrable (fun u=>f (a 0*u)*W (a 0*u)) gaugeHaar)
    (hD:AEStronglyMeasurable (fun u=>Df 0 u*W (a 0*u)+f (a 0*u)*DW 0 u) gaugeHaar)
    (bound:SU2→ℝ)
    (hbound:∀ᵐ u ∂gaugeHaar,∀ t∈ball (0:ℝ) R,
      ‖Df t u*W (a t*u)+f (a t*u)*DW t u‖≤bound u)
    (hBI:Integrable bound gaugeHaar)
    (hf:∀ᵐ u ∂gaugeHaar,∀ t∈ball (0:ℝ) R,HasDerivAt (fun z=>f (a z*u)) (Df t u) t)
    (hW:∀ᵐ u ∂gaugeHaar,∀ t∈ball (0:ℝ) R,HasDerivAt (fun z=>W (a z*u)) (DW t u) t)
    (hiF:Integrable (fun u=>Df 0 u*W u) gaugeHaar)
    (hiW:Integrable (fun u=>f u*DW 0 u) gaugeHaar):
    (∫ u,Df 0 u*W u ∂gaugeHaar)=-(∫ u,f u*DW 0 u ∂gaugeHaar):=by
  have hd:∀ᵐ u ∂gaugeHaar,∀ t∈ball (0:ℝ) R,HasDerivAt
      (fun z=>f (a z*u)*W (a z*u)) (Df t u*W (a t*u)+f (a t*u)*DW t u) t:=by
    filter_upwards [hf,hW] with u hu hw
    intro t ht
    exact (hu t ht).mul (hw t ht)
  obtain ⟨_,hzero⟩:=originalNativeHaarDerivative944 a (fun u=>f u*W u)
    (fun t u=>Df t u*W (a t*u)+f (a t*u)*DW t u) R hR hF hI hD bound hbound hBI hd
  simp only [ha,one_mul] at hzero
  rw [integral_add hiF hiW] at hzero
  linarith

#print axioms originalNativeHaarDerivative944
#print axioms originalNativeHaarIBP944
end
end XuGap
