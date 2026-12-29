import XuGap.OriginalNativeBondLocalFloor944
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace XuGap
noncomputable section
open MeasureTheory Set
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
set_option maxHeartbeats 1200000

/-- Any nonempty native compact open patch has positive normalized
Haar mass, and a product of finitely many such fixed patches is positive. -/
theorem originalNativeHaarPatchPos944 (P:Set SU2) (hP:IsOpen P) (hn:P.Nonempty):
    0<(gaugeHaar P).toReal:=by
  haveI:Measure.IsOpenPosMeasure gaugeHaar:=by
    change Measure.IsOpenPosMeasure XuGap.ActualSU2HaarU01.haar
    infer_instance
  exact ENNReal.toReal_pos (ne_of_gt (hP.measure_pos gaugeHaar hn)) (measure_ne_top gaugeHaar P)

theorem originalNativeBondPatchFloor944 (y B:ℝ) (hy:0≤y) (hB:y≤B) (q:SU2)
    (P:Set SU2) (hP:IsOpen P) (hn:P.Nonempty):
    0<Real.exp (-2*B)*(gaugeHaar P).toReal ∧
      Real.exp (-2*B)*(gaugeHaar P).toReal≤
      ∫ v in P,originalNativeBondDensity944 y q v ∂gaugeHaar :=by
  refine ⟨mul_pos (Real.exp_pos _) (originalNativeHaarPatchPos944 P hP hn),?_⟩
  have hc:Continuous (originalNativeBondDensity944 y q):=
    ((originalNativeBondRawContinuous944 y).comp (continuous_id.mul continuous_const)).div_const _
  have hi:Integrable (originalNativeBondDensity944 y q) gaugeHaar:=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h:=setIntegral_mono_on (integrable_const (Real.exp (-2*B))).integrableOn hi.integrableOn hP.measurableSet
    (fun v _=>(Real.exp_le_exp.mpr (by linarith : -2*B≤ -2*y)).trans (originalNativeBondFloor944 y hy q v))
  simpa [setIntegral_const,Measure.real,smul_eq_mul,mul_comm] using h

theorem originalNativeProductPatchFloor944 {I:Type} [Fintype I]
    (y B:ℝ) (hy:0≤y) (hB:y≤B) (q:I→SU2)
    (P:I→Set SU2) (hP:∀ i,IsOpen (P i)) (hn:∀ i,(P i).Nonempty):
    0<(∏ i,Real.exp (-2*B)*(gaugeHaar (P i)).toReal) ∧
    (∏ i,Real.exp (-2*B)*(gaugeHaar (P i)).toReal)≤
      ∏ i,∫ v in P i,originalNativeBondDensity944 y (q i) v ∂gaugeHaar:=by
  have hl(i:I):=originalNativeBondPatchFloor944 y B hy hB (q i) (P i) (hP i) (hn i)
  exact ⟨Finset.prod_pos (fun i _=>(hl i).1),Finset.prod_le_prod (fun i _=>(hl i).1.le) (fun i _=>(hl i).2)⟩

#print axioms originalNativeHaarPatchPos944
#print axioms originalNativeBondPatchFloor944
#print axioms originalNativeProductPatchFloor944
end
end XuGap
