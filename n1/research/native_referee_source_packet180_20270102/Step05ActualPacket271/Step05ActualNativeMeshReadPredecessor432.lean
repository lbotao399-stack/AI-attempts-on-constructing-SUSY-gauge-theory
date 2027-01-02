import Step05ActualNativeActualMeshAnchoredPolynomial432
import Step05ActualNativeFiniteCubicWardDivergence432

/-! The literal original cut+1 mesh coordinate shifts by the actual
negative stored predecessor, preserving the marked axis and color. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
variable {M:ℕ+}
local instance meshPredM:NeZero M.val:=⟨M.ne_zero⟩
theorem rawTopNativeMeshReadPredecessor432(cut:RawTopOrdinaryCoordinate432 M)(z:LiftVector)(i:Fin 4)(c:Fin 3):
    rawTopNativeMeshReadSlot432 (M:=M) cut (rawTopNativeLiftedStepEnd432 z (.inr i)) i c=
      ((retreat (rawTopNativeMeshReadSlot432 (M:=M) cut z i c).1.1 i,i),c):=by
  unfold rawTopNativeMeshReadSlot432
  congr 2
  change actualA0OriginalNativeSiteOfCoord432 _=stepEnd (actualA0OriginalNativeSiteOfCoord432 _) (.inr i)
  have h:actualA0OriginalNativeSiteCoord432
      (actualA0OriginalNativeSiteOfCoord432 (fun j=>((rawTopNativeLiftedStepEnd432 z (.inr i) j):ZMod M.val)-cut j-1))=
    actualA0OriginalNativeSiteCoord432
      (stepEnd (actualA0OriginalNativeSiteOfCoord432 (fun j=>(z j:ZMod M.val)-cut j-1)) (.inr i)):=by
    funext j
    rw [actualA0OriginalNativeStepCoord432]
    simp only [actualA0OriginalNativeCoordSite432,rawTopNativeLiftedStepEnd432,Int.cast_add]
    ring
  simpa only [actualA0OriginalNativeSiteCoordInv432] using congrArg actualA0OriginalNativeSiteOfCoord432 h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeMeshReadPredecessor432
