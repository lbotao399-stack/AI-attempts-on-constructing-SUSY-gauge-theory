import ActualOccupiedRegularBandSymbolAndPath432
import ActualOldOrdinaryOriginalCutAPSeam432

/-! Bridge the literal Paper actualOccupiedPaperAP to the
already strict arbitrary translated cut/same-lift original
ordinary native seam theorem. Original donor blob
1cbdb96f69d739659252fa03683c00e78845f813, tracked seven
standard-axiom reports. This fresh bridge is source-only,
not a further strict native replay. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSameLiftSeam851
open XuGap.ActualNativeSignedPathSeam948
open XuGap.ActualNativePathEdit948
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩

theorem actualFreshPaperStepEndNative432
    (x:Paper.Lattice N)(s:Step):
    actualOccupiedPaperEnd x s=
      actualOldOrdinaryOriginalStepEnd432 N.val x s:=by
  cases s <;> rfl

theorem actualFreshPaperStoredReadNative432
    (x:Paper.Lattice N)(s:Step):
    actualOccupiedPaperPositiveRead x s=
      actualOldOrdinaryOriginalStoredRead432 N.val x s:=by
  cases s <;> rfl

/-- Same actual physical stored predecessor for both
directions and the same arbitrary original cut. -/
theorem actualFreshPaperAPNative432(cut x:Paper.Lattice N)
    (p:List Step):
    actualOccupiedPaperAP cut x p=
      actualOldOrdinaryOriginalPathAP432 N.val cut x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [actualOccupiedPaperAP,actualOldOrdinaryOriginalPathAP432,
      actualOldOrdinaryOriginalStoredAP432,
      actualFreshPaperStoredReadNative432,actualFreshPaperStepEndNative432,ih]

/-- It is the SAME integer cover lift, not merely the same
periodic endpoint, that fixes the actual Paper AP phase. -/
theorem actualFreshPaperAPSameLift432(cut x:Paper.Lattice N)
    (p q:List Step)(h:SameLift p q):
    actualOccupiedPaperAP cut x p=actualOccupiedPaperAP cut x q:=by
  rw [actualFreshPaperAPNative432,actualFreshPaperAPNative432]
  exact actualOldOrdinaryOriginalPathAPSameLift432 cut x p q h

theorem actualFreshPaperAPAppend432(cut x:Paper.Lattice N)
    (p q:List Step):
    actualOccupiedPaperAP cut x (p++q)=
      actualOccupiedPaperAP cut x p*
        actualOccupiedPaperAP cut (actualOccupiedPaperRouteEnd x p) q:=by
  induction p generalizing x with
  | nil=>simp [actualOccupiedPaperAP,actualOccupiedPaperRouteEnd]
  | cons s p ih=>
    simp only [List.cons_append,actualOccupiedPaperAP,actualOccupiedPaperRouteEnd,ih]
    exact (mul_assoc _ _ _).symm

end
end Step17Source.Occupied.Marked
