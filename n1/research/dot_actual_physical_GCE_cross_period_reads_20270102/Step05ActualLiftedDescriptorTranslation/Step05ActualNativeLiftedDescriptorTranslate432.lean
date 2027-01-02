import Step05ActualNativeCrossPeriodPhysicalCovCoeff432

/-! Exact translation of the actual integral-cover descriptors.
Pinned root candidates will be differences to the true stored
locations, not distances to a nearest wrapped representative. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

def rawTopNativeLiftedDescriptorTranslate432(x:LiftVector)(d:RawTopNativeLiftedDescriptor432):RawTopNativeLiftedDescriptor432:=
  ((x+d.1.1,d.1.2),d.2)

theorem rawTopNativeLiftedStepEndTranslate432(x y:LiftVector)(s:Step):
    rawTopNativeLiftedStepEnd432 (x+y) s=x+rawTopNativeLiftedStepEnd432 y s:=by
  funext a
  simp [rawTopNativeLiftedStepEnd432,Pi.add_apply,add_assoc]

theorem rawTopNativeLiftedStepDescriptorTranslate432(x y:LiftVector)(s:Step):
    rawTopNativeLiftedStepDescriptor432 (x+y) s=
      rawTopNativeLiftedDescriptorTranslate432 x (rawTopNativeLiftedStepDescriptor432 y s):=by
  cases s
  · rfl
  · simp [rawTopNativeLiftedStepDescriptor432,rawTopNativeLiftedDescriptorTranslate432,
      rawTopNativeLiftedStepEndTranslate432]

theorem rawTopNativeLiftedPathDescriptorsTranslate432(x y:LiftVector)(p:List Step):
    rawTopNativeLiftedPathDescriptors432 (x+y) p=
      (rawTopNativeLiftedPathDescriptors432 y p).map (rawTopNativeLiftedDescriptorTranslate432 x):=by
  induction p generalizing y with
  | nil=>rfl
  | cons s p ih=>
    simp only [rawTopNativeLiftedPathDescriptors432,List.map_cons,rawTopNativeLiftedStepDescriptorTranslate432,
      rawTopNativeLiftedStepEndTranslate432,ih]

theorem rawTopNativeLiftedPathEndTranslate432(x y:LiftVector)(p:List Step):
    rawTopNativeLiftedPathEnd432 (x+y) p=x+rawTopNativeLiftedPathEnd432 y p:=by
  induction p generalizing y with
  | nil=>rfl
  | cons s p ih=>
    simp only [rawTopNativeLiftedPathEnd432,rawTopNativeLiftedStepEndTranslate432,ih]

theorem rawTopNativeLiftedCovDescriptorsTranslate432(x y:LiftVector)(p:List Step)(i j:Fin 4):
    rawTopNativeLiftedCovDescriptors432 (x+y) p i j=
      (rawTopNativeLiftedCovDescriptors432 y p i j).map (rawTopNativeLiftedDescriptorTranslate432 x):=by
  unfold rawTopNativeLiftedCovDescriptors432
  rw [List.map_append,rawTopNativeLiftedPathDescriptorsTranslate432,rawTopNativeLiftedPathEndTranslate432,
    rawTopNativeLiftedPathDescriptorsTranslate432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLiftedPathDescriptorsTranslate432
#print axioms Step17Source.Occupied.Marked.rawTopNativeLiftedCovDescriptorsTranslate432
