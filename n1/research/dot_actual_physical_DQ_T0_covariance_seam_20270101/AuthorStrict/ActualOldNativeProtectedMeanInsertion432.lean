import ActualOldNativePhysicalInputInsertion432
import ActualOldDirectReferenceDQCore432
/-! Literal protected root/connector/normalized matrix mean
under true physical group insertion. Same zL,zR and actual J-fold
member draw remain fixed. No independent re-fit or Q branch. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]
theorem actualOldNativeProtectedRootFrameInsertion432(U:Config n)(a:ActualFrameInput n)
    (r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(z:FrameVec I)(r0 x:I):
    actualFirstProtectedRootFrameMatrix432 (actualOldPhysicalInsertedField432 U a) r lift σ 0 z r0 x=
      actualFirstProtectedRootFrameMatrix432 U r lift σ a z r0 x:=by
  simp [actualFirstProtectedRootFrameMatrix432,actualOldPhysicalPathMatrixInsertion432]
theorem actualOldNativeProtectedRootInverseInsertion432(U:Config n)(a:ActualFrameInput n)
    (r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(z:FrameVec I)(r0 x:I):
    actualFirstProtectedRootFrameInverse432 (actualOldPhysicalInsertedField432 U a) r lift σ 0 z r0 x=
      actualFirstProtectedRootFrameInverse432 U r lift σ a z r0 x:=by
  simp [actualFirstProtectedRootFrameInverse432,actualOldPhysicalPathMatrixInsertion432]
theorem actualOldNativeProtectedConnectorMeanInsertion432(U:Config n)(a:ActualFrameInput n)
    (rL rR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)(zL zR:FrameVec I)(r0:I)
    (L J:ℕ)(axis:Fin 4)(member:ActualFirstVariableOffsetChoice L J→I):
    actualFirstProtectedConnectorMean432 (actualOldPhysicalInsertedField432 U a) rL rR lift σL σR
      0 zL zR r0 L J axis member=
    actualFirstProtectedConnectorMean432 U rL rR lift σL σR a zL zR r0 L J axis member:=by
  simp [actualFirstProtectedConnectorMean432,actualOldNativeProtectedRootFrameInsertion432,
    actualOldNativeProtectedRootInverseInsertion432,actualOldPhysicalPathMatrixInsertion432]

variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {L J:ℕ}
theorem actualOldNativeDirectPredictorMatrixInsertion432(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(a:ActualFrameInput N.val):
    actualOldDirectReferencePredictorMatrix432 N (actualOldPhysicalInsertedField432 U a) D=
      actualFirstProtectedNormalizedMean432
        (actualFirstProtectedConnectorMean432 U D.rootL D.rootR D.lift D.σL D.σR
          a D.zL D.zR D.r0 L J D.axis D.member):=by
  simp [actualOldDirectReferencePredictorMatrix432,actualOldNativeProtectedConnectorMeanInsertion432]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeProtectedConnectorMeanInsertion432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeDirectPredictorMatrixInsertion432
