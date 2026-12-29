import XuGap.OriginalNativeNoiseProduct944
import XuGap.OriginalNativeDirectionalConjugate944
import Mathlib.MeasureTheory.Constructions.Pi

namespace XuGap
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
set_option maxHeartbeats 1500000

def originalNativeRelativeEquiv944 {I:Type} (q c:I→SU2):
    (I→SU2)≃ᵐ (I→SU2):=
  MeasurableEquiv.piCongrRight (fun i=>
    ((MeasurableEquiv.mulRight (q i)⁻¹).trans (MeasurableEquiv.mulLeft (c i)⁻¹)).trans
      (MeasurableEquiv.mulRight (c i)))

theorem originalNativeRelativeEquiv_read944 {I:Type} (q c v:I→SU2) (i:I):
    originalNativeRelativeEquiv944 q c v i=(c i)⁻¹*(v i*(q i)⁻¹)*c i:=rfl

theorem originalNativeRelativePreserving944 {I:Type} [Fintype I] (q c:I→SU2):
    MeasurePreserving (originalNativeRelativeEquiv944 q c)
      (Measure.pi fun _=>gaugeHaar) (Measure.pi fun _=>gaugeHaar):=by
  letI:=originalNativeHaarRight944
  change MeasurePreserving (fun (v:I→SU2) i=>(c i)⁻¹*(v i*(q i)⁻¹)*c i) _ _
  refine measurePreserving_pi (fun _ :I=>gaugeHaar) (fun _ :I=>gaugeHaar) (f:=fun i u=>(c i)⁻¹*(u*(q i)⁻¹)*c i) ?_
  intro i
  exact (measurePreserving_mul_right gaugeHaar (c i)).comp
    ((measurePreserving_mul_left gaugeHaar (c i)⁻¹).comp
      (measurePreserving_mul_right gaugeHaar (q i)⁻¹))

def originalNativeHeldDensity944 {I:Type} [Fintype I]
    (y:I→ℝ) (q v:I→SU2):ℝ:=∏ i,originalNativeBondDensity944 (y i) (q i) (v i)

theorem originalNativeRelativeDensitySame944 {I:Type} [Fintype I]
    (y:I→ℝ) (q c v:I→SU2):
    originalNativeHeldDensity944 y q v=originalNativeRelativeDensity944 y (originalNativeRelativeEquiv944 q c v):=by
  unfold originalNativeHeldDensity944 originalNativeRelativeDensity944
  apply Finset.prod_congr rfl
  intro i _
  rw [originalNativeRelativeEquiv_read944,originalNativeIdentityDensityConj944]
  simp [originalNativeBondDensity944]

theorem originalNativeProductRead944 {I:Type} [Fintype I] (y:I→ℝ) (hy:∀ i,0≤y i) (f:(I→SU2)→ℝ):
    (∫ u,f u ∂originalNativeProductMeasure944 y)=
      ∫ u,f u*originalNativeRelativeDensity944 y u ∂(Measure.pi fun _=>gaugeHaar):=by
  rw [originalNativeProductDensity944 y hy]
  let w:=fun u=>Real.toNNReal (originalNativeRelativeDensity944 y u)
  have hc:Continuous (originalNativeRelativeDensity944 y):=by
    unfold originalNativeRelativeDensity944
    exact continuous_finset_prod _ fun i _=>(originalNativeIdentityDensityContinuous944 (y i)).comp (continuous_apply i)
  have hw:Measurable w:=continuous_real_toNNReal.measurable.comp hc.measurable
  have he(u:I→SU2):(w u:ℝ≥0∞)=ENNReal.ofReal (originalNativeRelativeDensity944 y u):=rfl
  simp_rw [←he]
  rw [integral_withDensity_eq_integral_smul hw]
  apply integral_congr_ae
  filter_upwards [] with u
  change (w u:ℝ)*f u=f u*originalNativeRelativeDensity944 y u
  have h0:0≤originalNativeRelativeDensity944 y u:=Finset.prod_nonneg fun i _=>(originalNativeBondDensityPositive944 (y i) (hy i) 1 (u i)).le
  rw [show (w u:ℝ)=originalNativeRelativeDensity944 y u from Real.coe_toNNReal _ h0,mul_comm]

/-- Same full actual conditional raw roster: relative innovation and
predictable color frame cancel exactly in law, for arbitrary full
retained read. Thus deterministic temperature means no dependence on
earlier predictor or tag in the relative innovation law. -/
theorem originalNativeRelativeRead944 {I:Type} [Fintype I] (y:I→ℝ) (hy:∀ i,0≤y i)
    (q c:I→SU2) (f:(I→SU2)→ℝ):
    (∫ v,f (originalNativeRelativeEquiv944 q c v)*originalNativeHeldDensity944 y q v
      ∂(Measure.pi fun _=>gaugeHaar))=∫ u,f u ∂originalNativeProductMeasure944 y:=by
  rw [originalNativeProductRead944 y hy]
  simp_rw [originalNativeRelativeDensitySame944 y q c]
  exact (originalNativeRelativePreserving944 q c).integral_comp'
    (fun u=>f u*originalNativeRelativeDensity944 y u)

#print axioms originalNativeRelativeEquiv_read944
#print axioms originalNativeRelativePreserving944
#print axioms originalNativeRelativeDensitySame944
#print axioms originalNativeProductRead944
#print axioms originalNativeRelativeRead944
end
end XuGap
