import ActualOldFrameAmbientPath432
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
local notation "G"=>ActualOldFrameAmbient432 n
local notation "E"=>G×(ActualFrameInput n×FrameVec I)

def actualOldAmbientProtectedRootFrame432
    (Ubar:G)(root:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (a:ActualFrameInput n)(z:FrameVec I)(r0 x:I):Mat2:=
  actualFrameExp (fun c=>-z (r0,c))*
    actualFrameExp (fun c=>z (x,c))*
    actualOldAmbientPathMatrix432 Ubar a root (actualOrderedLiftRoute σ (lift x))

def actualOldAmbientProtectedRootInverse432
    (Ubar:G)(root:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (a:ActualFrameInput n)(z:FrameVec I)(r0 x:I):Mat2:=
  actualOldAmbientPathMatrix432 Ubar a (endSigned root (actualOrderedLiftRoute σ (lift x)))
      (reverseGaugeRoute (actualOrderedLiftRoute σ (lift x)))*
    actualFrameExp (fun c=>-z (x,c))*
    actualFrameExp (fun c=>z (r0,c))

theorem actualOldAmbientProtectedRootFrameEntrySmooth432
    (r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(r0 x:I)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun az:E=>actualOldAmbientProtectedRootFrame432 az.1 r lift σ az.2.1 az.2.2 r0 x i j):=by
  unfold actualOldAmbientProtectedRootFrame432
  apply actualOldMatrixEntryProductSmooth432
  · intro i j
    apply actualOldMatrixEntryProductSmooth432
    · intro i j
      have h:ContDiff ℝ ⊤ (fun az:E=>fun c:Fin 3=>-az.2.2 (r0,c)):=by fun_prop
      exact (actualFrameExpEntrySmooth432 i j).comp h
    · intro i j
      have h:ContDiff ℝ ⊤ (fun az:E=>fun c:Fin 3=>az.2.2 (x,c)):=by fun_prop
      exact (actualFrameExpEntrySmooth432 i j).comp h
  · intro i j
    exact actualOldAmbientPathEntrySmooth432 r (actualOrderedLiftRoute σ (lift x)) i j

theorem actualOldAmbientProtectedRootInverseEntrySmooth432
    (r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(r0 x:I)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun az:E=>actualOldAmbientProtectedRootInverse432 az.1 r lift σ az.2.1 az.2.2 r0 x i j):=by
  unfold actualOldAmbientProtectedRootInverse432
  apply actualOldMatrixEntryProductSmooth432
  · intro i j
    apply actualOldMatrixEntryProductSmooth432
    · intro i j
      exact actualOldAmbientPathEntrySmooth432 (endSigned r (actualOrderedLiftRoute σ (lift x)))
        (reverseGaugeRoute (actualOrderedLiftRoute σ (lift x))) i j
    · intro i j
      have h:ContDiff ℝ ⊤ (fun az:E=>fun c:Fin 3=>-az.2.2 (x,c)):=by fun_prop
      exact (actualFrameExpEntrySmooth432 i j).comp h
  · intro i j
    have h:ContDiff ℝ ⊤ (fun az:E=>fun c:Fin 3=>az.2.2 (r0,c)):=by fun_prop
    exact (actualFrameExpEntrySmooth432 i j).comp h

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientProtectedRootFrameEntrySmooth432
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientProtectedRootInverseEntrySmooth432
