import ActualSamePredictorPatchGeometryJan02
import Step05ActualNativeCanonicalRectangle432
import ActualOrdinaryA0NativeStationaryRectangle432

/-! Bind the literal already chosen first raw Q0 positive
rectangle and ordinary A0 stationary rectangle: BOTH are the
older radius (J+3)L-1. The rounded-up radius is a separate
permitted physical kernel and is not substituted here.
Source-only until native dependency replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

def actualOriginalNativePatchChoice (step:ActualOrdinaryHistoryStep):
    ActualFixedPredictorPatchChoice step.L step.J :=
  ⟨(step.J+3)*step.L-1,actualFixedPatchOlderAdmissible step.L step.J step.hL⟩

theorem actualFirstRawRadiusEq (step:ActualOrdinaryHistoryStep):
    rawTopNativeStationaryRadius432 step=(actualOriginalNativePatchChoice step).radius := rfl

theorem actualOrdinaryStationaryRadiusEq (step:ActualOrdinaryHistoryStep):
    actualA0NativeStationaryPatchRadius432 step=(actualOriginalNativePatchChoice step).radius := rfl

theorem actualFirstRawStationaryLiftEq (step:ActualOrdinaryHistoryStep)
    (i:RawTopNativeStationaryRect432 step):
    rawTopNativeStationaryRectLift432 step i=
      actualA0NativeStationaryRectangleLift432 step i := rfl

theorem actualFirstRawStationaryRootEq (step:ActualOrdinaryHistoryStep):
    rawTopNativeStationaryRectRoot432 step=
      actualA0NativeStationaryRectangleRoot432 step := rfl

theorem actualFirstRawStationaryMemberEq (step:ActualOrdinaryHistoryStep)
    (d:ActualFirstVariableOffsetChoice step.L step.J):
    rawTopNativeStationaryRectMember432 step (actualFirstVariableOffset step.L step.J d)
        (rawTopNativeStationaryDrawBound432 step d)=
      actualA0NativeStationaryDrawMember432 step d := by
  unfold rawTopNativeStationaryRectMember432 actualA0NativeStationaryDrawMember432
    actualA0NativeStationaryRectangleMember432
  rfl

end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualFirstRawRadiusEq
#print axioms Step17Source.Occupied.Marked.actualOrdinaryStationaryRadiusEq
#print axioms Step17Source.Occupied.Marked.actualFirstRawStationaryLiftEq
#print axioms Step17Source.Occupied.Marked.actualFirstRawStationaryRootEq
#print axioms Step17Source.Occupied.Marked.actualFirstRawStationaryMemberEq
