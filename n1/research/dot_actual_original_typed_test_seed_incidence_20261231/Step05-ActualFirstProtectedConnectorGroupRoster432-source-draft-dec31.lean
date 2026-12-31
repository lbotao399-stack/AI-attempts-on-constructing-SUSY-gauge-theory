import ActualFirstProtectedPredictorReadAgreement432
import ActualFrameExpScalarAndChord432
import OriginalActualPredictorTrueMean851

/-! Literal actual protected normalized connector matrix is the
matrix of a finite physical SU2 group-word at each ordered
sample. This creates the exact quaternion group roster, not an
independent fitted predictor. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

def actualFirstFrameStepGroup432 (Ubar:Config n)(a:ActualFrameInput n)
    (x:Site n)(s:Step):SU2:=
  match s with
  | .inl j=>actualFrameExpGroup (fun c=>a ((x,j),c))*Ubar (x,j)
  | .inr j=>(Ubar (retreat x j,j))⁻¹*
      actualFrameExpGroup (fun c=>-a ((retreat x j,j),c))

theorem actualFirstFrameStepGroupMatrix432 (Ubar:Config n)(a:ActualFrameInput n)
    (x:Site n)(s:Step):
    fundamental (actualFirstFrameStepGroup432 Ubar a x s)=actualFrameStepMatrix Ubar a x s:=by
  cases s <;> simp [actualFirstFrameStepGroup432,actualFrameStepMatrix,
    fund_mul,fund_inv,actualFrameExpGroupMatrix]

def actualFirstFramePathGroup432 (Ubar:Config n)(a:ActualFrameInput n)
    (x:Site n)(p:List Step):SU2:=
  match p with
  | []=>1
  | s::q=>actualFirstFrameStepGroup432 Ubar a x s*
      actualFirstFramePathGroup432 Ubar a (stepEnd x s) q

theorem actualFirstFramePathGroupMatrix432 (Ubar:Config n)(a:ActualFrameInput n)
    (x:Site n)(p:List Step):
    fundamental (actualFirstFramePathGroup432 Ubar a x p)=actualFramePathMatrix Ubar a x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s q ih=>
      simp [actualFirstFramePathGroup432,actualFramePathMatrix,fund_mul,
        actualFirstFrameStepGroupMatrix432,ih]

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstProtectedRootFrameGroup432 (Ubar:Config n)(root:Site n)(lift:I→LiftVector)
    (σ:FrameOrder)(a:ActualFrameInput n)(z:FrameVec I)(r0 x:I):SU2:=
  actualFrameExpGroup (fun c=>-z (r0,c))*
    actualFrameExpGroup (fun c=>z (x,c))*
    actualFirstFramePathGroup432 Ubar a root (actualOrderedLiftRoute σ (lift x))

def actualFirstProtectedRootFrameInverseGroup432
    (Ubar:Config n)(root:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (a:ActualFrameInput n)(z:FrameVec I)(r0 x:I):SU2:=
  actualFirstFramePathGroup432 Ubar a
    (endSigned root (actualOrderedLiftRoute σ (lift x)))
    (reverseGaugeRoute (actualOrderedLiftRoute σ (lift x)))*
    actualFrameExpGroup (fun c=>-z (x,c))*
    actualFrameExpGroup (fun c=>z (r0,c))

theorem actualFirstProtectedRootFrameGroupMatrix432
    (Ubar:Config n)(root:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (a:ActualFrameInput n)(z:FrameVec I)(r0 x:I):
    fundamental (actualFirstProtectedRootFrameGroup432 Ubar root lift σ a z r0 x)=
      actualFirstProtectedRootFrameMatrix432 Ubar root lift σ a z r0 x:=by
  simp [actualFirstProtectedRootFrameGroup432,actualFirstProtectedRootFrameMatrix432,
    fund_mul,actualFrameExpGroupMatrix,actualFirstFramePathGroupMatrix432]

theorem actualFirstProtectedRootFrameInverseGroupMatrix432
    (Ubar:Config n)(root:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (a:ActualFrameInput n)(z:FrameVec I)(r0 x:I):
    fundamental (actualFirstProtectedRootFrameInverseGroup432 Ubar root lift σ a z r0 x)=
      actualFirstProtectedRootFrameInverse432 Ubar root lift σ a z r0 x:=by
  simp [actualFirstProtectedRootFrameInverseGroup432,actualFirstProtectedRootFrameInverse432,
    fund_mul,actualFrameExpGroupMatrix,actualFirstFramePathGroupMatrix432]

def actualFirstProtectedConnectorGroup432
    (Ubar:Config n)(rootL rootR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)
    (a:ActualFrameInput n)(zL zR:FrameVec I)(r0:I)(L J:ℕ)(axis:Fin 4)
    (member:ActualFirstVariableOffsetChoice L J→I)(d:ActualFirstVariableOffsetChoice L J):SU2:=
  actualFirstProtectedRootFrameGroup432 Ubar rootL lift σL a zL r0 (member d)*
  actualFirstFramePathGroup432 Ubar a
    (endSigned rootL (canonicalRoute (actualFirstVariableOffset L J d)))
    (List.replicate L (.inl axis))*
  actualFirstProtectedRootFrameInverseGroup432 Ubar rootR lift σR a zR r0 (member d)

theorem actualFirstProtectedConnectorGroupMeanMatrix432
    (Ubar:Config n)(rootL rootR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)
    (a:ActualFrameInput n)(zL zR:FrameVec I)(r0:I)(L J:ℕ)(axis:Fin 4)
    (member:ActualFirstVariableOffsetChoice L J→I):
    actualFirstProtectedConnectorMean432 Ubar rootL rootR lift σL σR a zL zR r0 L J axis member=
      (1/(L:ℂ)^(4*J)) • ∑d:ActualFirstVariableOffsetChoice L J,
        fundamental (actualFirstProtectedConnectorGroup432 Ubar rootL rootR lift σL σR
          a zL zR r0 L J axis member d):=by
  unfold actualFirstProtectedConnectorMean432
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  simp [actualFirstProtectedConnectorGroup432,fund_mul,
    actualFirstProtectedRootFrameGroupMatrix432,actualFirstFramePathGroupMatrix432,
    actualFirstProtectedRootFrameInverseGroupMatrix432]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstProtectedConnectorGroupMeanMatrix432
