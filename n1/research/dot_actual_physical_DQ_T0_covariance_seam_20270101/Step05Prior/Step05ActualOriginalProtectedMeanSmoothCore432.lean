import Step05ActualOriginalProtectedSampleSmoothCore432

/-! Fixed-U actual protected root frames and true complete J-fold
connector mean smooth in the literal physical input and frame
coordinates. No derivative or source fit added. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "E"=>ActualFrameInput n×FrameVec I

local notation "F"=>ActualFrameInput n×(FrameVec I×FrameVec I)
variable {L J:ℕ}
theorem actualOldProtectedConnectorMeanEntrySmooth432(U:Config n)
    (rL rR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)(r0:I)(axis:Fin 4)
    (member:ActualFirstVariableOffsetChoice L J→I)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun az:F=>actualFirstProtectedConnectorMean432 U rL rR lift σL σR
       az.1 az.2.1 az.2.2 r0 L J axis member i j):=by
  unfold actualFirstProtectedConnectorMean432
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro d _
  exact actualOldProtectedConnectorSampleEntrySmooth432 U rL rR lift σL σR r0 axis member d i j

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldProtectedConnectorMeanEntrySmooth432
