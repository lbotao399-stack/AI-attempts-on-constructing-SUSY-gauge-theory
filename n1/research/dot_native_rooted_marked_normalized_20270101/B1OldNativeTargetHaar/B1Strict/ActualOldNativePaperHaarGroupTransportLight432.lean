import B7ActualOldAuthorPhysicalGroupHaar432
import ActualPortSU2HaarLight432
/-! Exact original old→native→literal Paper SU2 normalized Haar
route, using both already native verified pointwise group maps.
Same defining matrix, fixed one-link bare law only. -/
namespace Step17Source.Occupied.Marked
open MeasureTheory Matrix
open B7ActualOldAuthorPhysicalGroup
noncomputable section
local instance : MeasurableSpace Paper.TargetMatrixSU2 := borel _
local instance : BorelSpace Paper.TargetMatrixSU2 := ⟨rfl⟩
abbrev NativeSU2432:=XuGap.ActualSU2HaarU01.SU2
def actualOldNativePaperOwnerEquivLight432:NativeSU2432≃*Paper.TargetMatrixSU2:=
  groupEquiv.trans Paper.actualPortSU2MatrixEquiv432
def actualOldNativePaperSourceEquivLight432:Paper.TargetMatrixSU2≃*NativeSU2432:=
  actualOldNativePaperOwnerEquivLight432.symm
def actualOldNativePaperSourceLinkLight432(g:Paper.TargetMatrixSU2):NativeSU2432:=actualOldNativePaperSourceEquivLight432 g
def actualOldNativePaperOwnerLinkLight432(g:NativeSU2432):Paper.TargetMatrixSU2:=actualOldNativePaperOwnerEquivLight432 g
theorem actualOldNativePaperSourceContinuousLight432:Continuous actualOldNativePaperSourceLinkLight432:=
  continuous_groupEquiv_symm.comp Paper.actualPortSU2MatrixInverseContinuousLight432
theorem actualOldNativePaperOwnerContinuousLight432:Continuous actualOldNativePaperOwnerLinkLight432:=
  Paper.actualPortSU2MatrixContinuousLight432.comp continuous_groupEquiv
def actualOldNativePaperMeasEquivLight432:Paper.TargetMatrixSU2≃ᵐNativeSU2432 where
  toEquiv:=actualOldNativePaperSourceEquivLight432.toEquiv
  measurable_toFun:=actualOldNativePaperSourceContinuousLight432.measurable
  measurable_invFun:=actualOldNativePaperOwnerContinuousLight432.measurable
theorem actualOldNativePaperOwnerHaarMapLight432:
    Measure.map actualOldNativePaperOwnerLinkLight432 XuGap.ActualSU2HaarU01.haar=Paper.actualPortTargetHaarLight432:=by
  have he:actualOldNativePaperOwnerLinkLight432=Paper.actualPortSU2MatrixEquiv432∘groupEquiv:=rfl
  rw [he,←Measure.map_map Paper.actualPortSU2MatrixContinuousLight432.measurable continuous_groupEquiv.measurable,
    author_haar_forward.map_eq,Paper.actualPortSU2MatrixHaarLight432] <;> rfl
theorem actualOldNativePaperHaarPreservingLight432:
    MeasurePreserving actualOldNativePaperMeasEquivLight432 Paper.actualPortTargetHaarLight432 XuGap.ActualSU2HaarU01.haar:=by
  refine ⟨actualOldNativePaperMeasEquivLight432.measurable,?_⟩
  change Measure.map actualOldNativePaperSourceLinkLight432 Paper.actualPortTargetHaarLight432=_
  rw [←actualOldNativePaperOwnerHaarMapLight432,Measure.map_map actualOldNativePaperSourceContinuousLight432.measurable
    actualOldNativePaperOwnerContinuousLight432.measurable]
  simp [actualOldNativePaperSourceLinkLight432,actualOldNativePaperOwnerLinkLight432,actualOldNativePaperSourceEquivLight432,Function.comp_def]
theorem actualOldNativeRightHaar432(q:NativeSU2432):
    Measure.map (fun u:NativeSU2432=>u*q) XuGap.ActualSU2HaarU01.haar=
      XuGap.ActualSU2HaarU01.haar:=by
  let μ:=Measure.map (fun u:NativeSU2432=>u*q) XuGap.ActualSU2HaarU01.haar
  have hmeas:Measurable (fun u:NativeSU2432=>u*q):=measurable_mul_const q
  letI:IsProbabilityMeasure μ:=Measure.isProbabilityMeasure_map hmeas.aemeasurable
  letI:Measure.IsMulLeftInvariant μ:=isMulLeftInvariant_map_mul_right (μ:=XuGap.ActualSU2HaarU01.haar) q
  exact XuGap.ActualSU2HaarU01.haar_unique μ
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePaperOwnerHaarMapLight432
#print axioms Step17Source.Occupied.Marked.actualOldNativePaperHaarPreservingLight432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRightHaar432
