import ActualOldFramePathEntrySmooth432
import ActualOldProtectedConnectorMeanGauge432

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

theorem actualOldProtectedRootFrameEntrySmooth432(U:Config n)
    (r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(r0 x:I)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun az:E=>actualFirstProtectedRootFrameMatrix432 U r lift σ az.1 az.2 r0 x i j):=by
  unfold actualFirstProtectedRootFrameMatrix432
  apply actualOldMatrixEntryProductSmooth432
  · intro i j
    apply actualOldMatrixEntryProductSmooth432
    · intro i j
      have h:ContDiff ℝ ⊤ (fun az:E=>fun c:Fin 3=>-az.2 (r0,c)):=by fun_prop
      exact (actualFrameExpEntrySmooth432 i j).comp h
    · intro i j
      have h:ContDiff ℝ ⊤ (fun az:E=>fun c:Fin 3=>az.2 (x,c)):=by fun_prop
      exact (actualFrameExpEntrySmooth432 i j).comp h
  · intro i j
    exact actualOldFramePathEntrySmooth432 U r (actualOrderedLiftRoute σ (lift x)) i j

theorem actualOldProtectedRootInverseEntrySmooth432(U:Config n)
    (r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(r0 x:I)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun az:E=>actualFirstProtectedRootFrameInverse432 U r lift σ az.1 az.2 r0 x i j):=by
  unfold actualFirstProtectedRootFrameInverse432
  apply actualOldMatrixEntryProductSmooth432
  · intro i j
    apply actualOldMatrixEntryProductSmooth432
    · intro i j
      exact actualOldFramePathEntrySmooth432 U (endSigned r (actualOrderedLiftRoute σ (lift x)))
        (reverseGaugeRoute (actualOrderedLiftRoute σ (lift x))) i j
    · intro i j
      have h:ContDiff ℝ ⊤ (fun az:E=>fun c:Fin 3=>-az.2 (x,c)):=by fun_prop
      exact (actualFrameExpEntrySmooth432 i j).comp h
  · intro i j
    have h:ContDiff ℝ ⊤ (fun az:E=>fun c:Fin 3=>az.2 (r0,c)):=by fun_prop
    exact (actualFrameExpEntrySmooth432 i j).comp h


end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldProtectedRootFrameEntrySmooth432
#print axioms Step17Source.Occupied.HardTwo.actualOldProtectedRootInverseEntrySmooth432
