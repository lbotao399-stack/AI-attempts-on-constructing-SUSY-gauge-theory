import ActualOldCompactGivenMinSameRaw432
import ActualOldFrameExpSmooth432
import ActualFramePairChordSquare432
import ActualOldFrameJacobianGauge432
/-! Exact physical insertion rebase: the original left-trivialized
fine link input a is a real group-valued configuration, so a fresh
zero-input read of the displaced field equals the old input read.
This preserves both forward and inverse signed links, path products,
the full original objective and the completed frame stationarity. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldPhysicalInsertedField432(U:Config n)(a:ActualFrameInput n):Config n:=
  fun e=>actualFrameExpGroup (fun c=>a (e,c))*U e

theorem actualOldPhysicalInsertedFieldZero432(U:Config n):
    actualOldPhysicalInsertedField432 U 0=U:=by
  funext e
  have hz:actualFrameExpGroup (fun _:Fin 3=>(0:ℝ))=1:=actualOldFrameExpGroupZero432
  simp [actualOldPhysicalInsertedField432,hz]

theorem actualOldPhysicalStepGroupInsertion432(U:Config n)(a:ActualFrameInput n)(x:Site n)(s:Step):
    actualFrameStepGroup432 (actualOldPhysicalInsertedField432 U a) 0 x s=
      actualFrameStepGroup432 U a x s:=by
  have hz:actualFrameExpGroup (fun _:Fin 3=>(0:ℝ))=1:=actualOldFrameExpGroupZero432
  cases s with
  | inl j=>simp [actualFrameStepGroup432,actualOldPhysicalInsertedField432,hz]
  | inr j=>
    simp only [actualFrameStepGroup432,actualOldPhysicalInsertedField432,mul_inv_rev,Pi.zero_apply,neg_zero,
      hz,mul_one,actualOldFrameExpGroupNegInv432]

theorem actualOldPhysicalPathGroupInsertion432(U:Config n)(a:ActualFrameInput n)(x:Site n)(p:List Step):
    actualFramePathGroup432 (actualOldPhysicalInsertedField432 U a) 0 x p=
      actualFramePathGroup432 U a x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp [actualFramePathGroup432,actualOldPhysicalStepGroupInsertion432,ih]

theorem actualOldPhysicalStepMatrixInsertion432(U:Config n)(a:ActualFrameInput n)(x:Site n)(s:Step):
    actualFrameStepMatrix (actualOldPhysicalInsertedField432 U a) 0 x s=
      actualFrameStepMatrix U a x s:=by
  rw [←actualFrameStepGroupRead432,←actualFrameStepGroupRead432,actualOldPhysicalStepGroupInsertion432]

theorem actualOldPhysicalPathMatrixInsertion432(U:Config n)(a:ActualFrameInput n)(x:Site n)(p:List Step):
    actualFramePathMatrix (actualOldPhysicalInsertedField432 U a) 0 x p=
      actualFramePathMatrix U a x p:=by
  rw [←actualFramePathGroupRead432,←actualFramePathGroupRead432,actualOldPhysicalPathGroupInsertion432]

variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
theorem actualOldPhysicalPairMatrixInsertion432(U:Config n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(i j:I)(o:J):
    actualFramePairMatrix (actualOldPhysicalInsertedField432 U a) W 0 i j o=
      actualFramePairMatrix U W a i j o:=by
  simp [actualFramePairMatrix,actualOldPhysicalPathMatrixInsertion432]

theorem actualOldPhysicalObjectiveInsertion432(U:Config n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z:FrameVec I):
    actualFrameObjective (actualOldPhysicalInsertedField432 U a) W 0 z=
      actualFrameObjective U W a z:=by
  simp [actualFrameObjective,actualOldPhysicalPairMatrixInsertion432]

theorem actualOldPhysicalGradientInsertion432(U:Config n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z:FrameVec I):
    actualFrameGradient (actualOldPhysicalInsertedField432 U a) W 0 z=
      actualFrameGradient U W a z:=by
  funext p
  unfold actualFrameGradient
  simp_rw [actualOldPhysicalObjectiveInsertion432]

theorem actualOldPhysicalYInsertion432(U:Config n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z:FrameVec I):
    actualFrameY (actualOldPhysicalInsertedField432 U a) W 0 z=
      actualFrameY U W a z:=by
  simp [actualFrameY,actualOldPhysicalGradientInsertion432]

theorem actualOldPhysicalJacobianInsertion432(U:Config n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z:FrameVec I):
    actualFrameJacobian (actualOldPhysicalInsertedField432 U a) W 0 z=
      actualFrameJacobian U W a z:=by
  ext i j
  unfold actualFrameJacobian
  simp_rw [actualOldPhysicalYInsertion432]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalInsertedFieldZero432
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalPathGroupInsertion432
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalPathMatrixInsertion432
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalYInsertion432
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalJacobianInsertion432
