import LiteralPatch.Geometry

/-! Reversing the axis order and the lifted displacement gives the exact reversed path as a list. This holds before reduction modulo the period. -/
namespace XuGap.LiteralPatch
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851 ActualOldReverseRawTaggedPredictor432
open ActualRepairCompatiblePair851 ActualFrameCompletedProjector851
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open ActualNativePathEdit948 (reverseStep)
open AxialCopies (retrace)

theorem axis_back (j : Fin 4) (v : ℤ) :
    axisRoute j (-v) = retrace (axisRoute j v) := by
  rcases lt_trichotomy v 0 with h|h|h
  · simp [retrace,axisRoute,h,reverseStep]; omega
  · simp [h,axisRoute,retrace]
  · simp [retrace,axisRoute,show ¬ v < 0 by omega,reverseStep]; omega

theorem append_back (p q : List Step) : retrace (p++q) = retrace q ++ retrace p := by
  simp [retrace]

theorem path_back (o : FrameOrder) (v : LiftVector) :
    actualOrderedLiftRoute (reverseOrder o) (-v) = retrace (actualOrderedLiftRoute o v) := by
  have a : reverseOrder o 0 = o 3 := rfl
  have b : reverseOrder o 1 = o 2 := rfl
  have c : reverseOrder o 2 = o 1 := rfl
  have d : reverseOrder o 3 = o 0 := rfl
  simp only [actualOrderedLiftRoute,append_back,a,b,c,d,Pi.neg_apply,axis_back,List.append_assoc]

theorem empty (o : FrameOrder) : actualOrderedLiftRoute o 0 = [] := by
  simp [actualOrderedLiftRoute,axisRoute]

end
end XuGap.LiteralPatch
#print axioms XuGap.LiteralPatch.axis_back
#print axioms XuGap.LiteralPatch.append_back
#print axioms XuGap.LiteralPatch.path_back
#print axioms XuGap.LiteralPatch.empty
