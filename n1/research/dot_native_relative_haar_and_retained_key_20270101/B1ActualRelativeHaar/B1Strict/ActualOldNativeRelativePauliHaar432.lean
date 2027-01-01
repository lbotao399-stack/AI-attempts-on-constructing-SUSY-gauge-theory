import ActualOldNativePauliChartInverse432
/-! Literal native right-translated Pauli coordinate chart at any
fixed actual coarse replica link. The normalized bare one-link
Haar law pushes to the same density under the actual relative
U times replica inverse. No interacting law equality. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open MeasureTheory Set
noncomputable section
def actualOldNativeRelativeHemisphere432(q:SU2):Set SU2:=
  (fun u:SU2=>u*q⁻¹) ⁻¹' actualOldNativePauliHemisphere432
def actualOldNativeRelativePauliLog432(q u:SU2):Fin 3→ℝ:=
  actualOldNativePauliLog432 (u*q⁻¹)
theorem actualOldNativeRelativeHaarRestriction432(q:SU2):
    Measure.map (fun u:SU2=>u*q⁻¹)
      (XuGap.ActualSU2HaarU01.haar.restrict (actualOldNativeRelativeHemisphere432 q))=
    XuGap.ActualSU2HaarU01.haar.restrict actualOldNativePauliHemisphere432:=by
  have hf:Measurable (fun u:SU2=>u*q⁻¹):=measurable_mul_const q⁻¹
  ext t ht
  rw [Measure.map_apply hf ht,Measure.restrict_apply (hf ht),Measure.restrict_apply ht]
  calc
    _=XuGap.ActualSU2HaarU01.haar ((fun u:SU2=>u*q⁻¹) ⁻¹' (t∩actualOldNativePauliHemisphere432)):=rfl
    _=(Measure.map (fun u:SU2=>u*q⁻¹) XuGap.ActualSU2HaarU01.haar) (t∩actualOldNativePauliHemisphere432):=
      (Measure.map_apply hf (ht.inter actualOldNativePauliHemisphereMeasurable432)).symm
    _=_:=by rw [actualOldNativeRightHaar432 q⁻¹]
theorem actualOldNativeRelativeHaarDensity432(q:SU2):
    Measure.map (actualOldNativeRelativePauliLog432 q)
      (XuGap.ActualSU2HaarU01.haar.restrict (actualOldNativeRelativeHemisphere432 q))=
    (volume.restrict lieOpenBall).withDensity pauliHaarDensity:=by
  change Measure.map (actualOldNativePauliLog432∘(fun u:SU2=>u*q⁻¹)) _=_
  rw [←Measure.map_map actualOldNativePauliLogMeasurable432 (measurable_mul_const q⁻¹),
    actualOldNativeRelativeHaarRestriction432,actualOldNativePauliHaarDensityRebind432]
theorem actualOldNativeRelativePauliChart432(q:SU2)(v:Fin 3→ℝ)
    (h:actualOldNativePauliRadius432 v<Real.pi/2):
    actualFrameExpGroup v*q∈actualOldNativeRelativeHemisphere432 q ∧
      actualOldNativeRelativePauliLog432 q (actualFrameExpGroup v*q)=v:=by
  have he:actualFrameExpGroup v*q*q⁻¹=actualFrameExpGroup v:=by group
  constructor
  · change 0<(fundamental (actualFrameExpGroup v*q*q⁻¹) 0 0).re
    rw [he]
    exact actualOldNativeFramePositiveHemisphere432 v h
  · unfold actualOldNativeRelativePauliLog432
    rw [he]
    exact actualOldNativePauliLogFrame432 v h
theorem actualOldNativeRelativePauliExpLog432(q u:SU2)
    (hu:u∈actualOldNativeRelativeHemisphere432 q):
    actualFrameExpGroup (actualOldNativeRelativePauliLog432 q u)*q=u:=by
  have h:=actualOldNativePauliFrameLog432 (u*q⁻¹) hu
  unfold actualOldNativeRelativePauliLog432
  rw [h]
  group
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRelativeHaarRestriction432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRelativeHaarDensity432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRelativePauliChart432

#print axioms Step17Source.Occupied.Marked.actualOldNativeRelativePauliExpLog432
