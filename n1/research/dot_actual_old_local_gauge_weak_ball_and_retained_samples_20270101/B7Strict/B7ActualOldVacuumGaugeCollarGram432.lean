import B7ActualOldLocalMagneticReadHaar432
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Exact original cutoffBump and collar from XuGap ActualFiniteSU2OverlapU01:
the translated half-vector kernel of OA Gram Plane, before Wilson tensors. -/
noncomputable section
namespace B7ActualOldVacuumGaugeGram
open XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
open scoped Matrix

theorem mat_mul (u v:SU2):fundamental (u*v)=fundamental u*fundamental v:=rfl
theorem mat_inv (u:SU2):fundamental u⁻¹=star (fundamental u):=rfl

def bumpTranslate (u v:SU2):ℝ := cutoffBump (fundamental (u⁻¹*v))

theorem actual_collar_half (u w:SU2)
    (hf:AEStronglyMeasurable (fun v:SU2=>bumpTranslate u v*bumpTranslate w v) gaugeHaar):
    collar (fundamental (u⁻¹*w)) =
      ∫v:SU2,bumpTranslate u v*bumpTranslate w v ∂gaugeHaar:=by
  have h:=measurePreserving_mul_left gaugeHaar u
  have hm:AEStronglyMeasurable (fun v:SU2=>bumpTranslate u v*bumpTranslate w v)
      (Measure.map (fun v:SU2=>u*v) gaugeHaar):=by rw [h.map_eq]; exact hf
  calc
    _ = ∫v:SU2,bumpTranslate u (u*v)*bumpTranslate w (u*v) ∂gaugeHaar := by
      unfold collar
      apply integral_congr_ae
      filter_upwards [] with v
      simp only [bumpTranslate,←mat_inv,←mat_mul]
      simp [mul_assoc]
    _ = _ := by rw [← integral_map h.aemeasurable hm,h.map_eq]

theorem original_bumpTranslate_measurable (u:SU2):Measurable (bumpTranslate u):=by
  unfold bumpTranslate cutoffBump traceReal fundamental XuGap.ActualSU2HaarU01.mat
  have hMat:Continuous (fun v:SU2=>(↑↑v:Mat2)):=
    continuous_subtype_val.comp continuous_subtype_val
  have hMov:Continuous (fun v:SU2=>(↑↑(u⁻¹*v):Mat2)):=
    hMat.comp (continuous_const.mul continuous_id)
  have h:Measurable (fun v:SU2=> (Matrix.trace (↑↑(u⁻¹*v):Mat2)).re):=
    (Complex.continuous_re.comp hMov.matrix_trace).measurable
  exact Measurable.ite (measurableSet_lt ((measurable_const.mul (measurable_const.sub h))) measurable_const)
    (Real.continuous_exp.measurable.comp ((measurable_const.sub (measurable_const.mul (measurable_const.sub h))).inv.neg))
    measurable_const

theorem actual_collar_half_unconditional (u w:SU2):
    collar (fundamental (u⁻¹*w)) =
      ∫v:SU2,bumpTranslate u v*bumpTranslate w v ∂gaugeHaar:=
  actual_collar_half u w ((original_bumpTranslate_measurable u).mul (original_bumpTranslate_measurable w)).aestronglyMeasurable

end B7ActualOldVacuumGaugeGram

#print axioms B7ActualOldVacuumGaugeGram.actual_collar_half
#print axioms B7ActualOldVacuumGaugeGram.actual_collar_half_unconditional

