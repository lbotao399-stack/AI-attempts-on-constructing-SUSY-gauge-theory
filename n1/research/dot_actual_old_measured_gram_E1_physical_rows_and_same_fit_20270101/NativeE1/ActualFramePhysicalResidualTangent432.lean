import ActualFrameFullPairFlatTangent432
import ActualOldFramePathEntrySmooth432
import ActualOldFrameGradientJointSmooth432
import ActualZeroResidualGradientTangent432
import Mathlib.Analysis.Complex.Basic

/-! Literal current actual pair residual coordinates and their
mixed gradient tangent, not a generic Hessian value supplied by
a fitted row. The zero residual kills the unknown second jet. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

def actualFrameResidualComplex432
    (W:ActualFramePairRoutes n I J)(x u:I)(o:J)(i j:Fin 2)
    (az:ActualFrameInput n×FrameVec I):ℂ:=
  (actualFrameFullPairMatrix432 (fun _=>1) W az.1 az.2 x u o-(1:Mat2)) i j

def actualFrameResidualCoord432
    (W:ActualFramePairRoutes n I J)(x u:I)(o:J)(i j:Fin 2)(imag:Bool)
    (az:ActualFrameInput n×FrameVec I):ℝ:=
  if imag then (actualFrameResidualComplex432 W x u o i j az).im
  else (actualFrameResidualComplex432 W x u o i j az).re

def actualFrameResidualCoordTangent432
    (W:ActualFramePairRoutes n I J)(A:ActualFrameInput n)(Z:FrameVec I)
    (x u:I)(o:J)(i j:Fin 2)(imag:Bool):ℝ:=
  let v:=actualFrameLie (actualFrameFullPairTangent432 W A Z x u o) i j
  if imag then v.im else v.re

theorem actualFrameResidualComplexSmooth432
    (W:ActualFramePairRoutes n I J)(x u:I)(o:J)(i j:Fin 2):
    ContDiff ℝ ⊤ (actualFrameResidualComplex432 W x u o i j):=by
  have h:=actualOldFrameResidualEntrySmooth432 (fun _=>1) W x u o i j
  change ContDiff ℝ ⊤ (fun az:ActualFrameInput n×FrameVec I=>
    (actualFrameFullPairMatrix432 (fun _=>1) W az.1 az.2 x u o) i j-(1:Mat2) i j)
  exact h.sub (contDiff_const (c:=(1:Mat2) i j))

theorem actualFrameResidualCoordSmooth432
    (W:ActualFramePairRoutes n I J)(x u:I)(o:J)(i j:Fin 2)(imag:Bool):
    ContDiff ℝ ⊤ (actualFrameResidualCoord432 W x u o i j imag):=by
  cases imag
  · exact Complex.reCLM.contDiff.comp (actualFrameResidualComplexSmooth432 W x u o i j)
  · exact Complex.imCLM.contDiff.comp (actualFrameResidualComplexSmooth432 W x u o i j)

theorem actualFrameResidualCoordZero432
    (W:ActualFramePairRoutes n I J)(x u:I)(o:J)(i j:Fin 2)(imag:Bool):
    actualFrameResidualCoord432 W x u o i j imag (0,0)=0:=by
  have hP:actualFramePairMatrix (fun _=>1) W (0:ActualFrameInput n) x u o=1:=by
    simpa using actualFramePairMatrixFlatZero432 W 0 x u o
  cases imag <;> simp [actualFrameResidualCoord432,actualFrameResidualComplex432,
    actualFrameFullPairMatrix432,show (fun _:Fin 3=>(0:ℝ))=0 from rfl,actualFrameExpAtZero432,hP]

theorem actualFrameResidualCoordLineTangent432
    (W:ActualFramePairRoutes n I J)(A:ActualFrameInput n)(Z:FrameVec I)
    (x u:I)(o:J)(i j:Fin 2)(imag:Bool):
    HasDerivAt (fun t:ℝ=>actualFrameResidualCoord432 W x u o i j imag (t • A,t • Z))
      (actualFrameResidualCoordTangent432 W A Z x u o i j imag) 0:=by
  have h:HasDerivAt (fun t:ℝ=>actualFrameResidualComplex432 W x u o i j (t • A,t • Z))
      (actualFrameLie (actualFrameFullPairTangent432 W A Z x u o) i j) 0:=by
    simpa [actualFrameResidualComplex432,Matrix.sub_apply] using
      (actualFrameFullPairFlatTangent432 W A Z x u o i j).sub_const ((1:Mat2) i j)
  cases imag
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h

set_option maxHeartbeats 1000000 in
theorem actualFrameResidualCoordSlotTangent432
    (W:ActualFramePairRoutes n I J)(x u:I)(o:J)(i j:Fin 2)(imag:Bool)
    (e:FrameVec I):
    fderiv ℝ (fun z=>actualFrameResidualCoord432 W x u o i j imag (0,z)) 0 e=
      actualFrameResidualCoordTangent432 W 0 e x u o i j imag:=by
  have hmap:ContDiff ℝ ⊤ (fun z:FrameVec I=>((0:ActualFrameInput n),z)):=by fun_prop
  have hD: DifferentiableAt ℝ
    (fun z:FrameVec I=>actualFrameResidualCoord432 W x u o i j imag (0,z)) 0:=
    (((actualFrameResidualCoordSmooth432 W x u o i j imag).comp hmap).differentiable (by simp)) 0
  have ht:HasDerivAt (fun t:ℝ=>t • e) e 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const e
  have hd:=hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
  have hv:=actualFrameResidualCoordLineTangent432 W 0 e x u o i j imag
  have he : ((fun z:FrameVec I=>actualFrameResidualCoord432 W x u o i j imag (0,z)) ∘ fun t:ℝ=>t • e)=
      (fun t:ℝ=>actualFrameResidualCoord432 W x u o i j imag (t • (0:ActualFrameInput n),t • e)):=by
    funext t
    simp [Function.comp_def]
  rw [he] at hd
  exact hd.unique (by convert hv using 1 <;> rfl)

set_option maxHeartbeats 1500000 in
/-- Derivative of exact square residual partial at flat. The
gradient partial uses the same actual input and z coordinates. -/
theorem actualFrameResidualSquareSlotTangent432
    (W:ActualFramePairRoutes n I J)(A:ActualFrameInput n)(Z e:FrameVec I)
    (x u:I)(o:J)(i j:Fin 2)(imag:Bool):
    HasDerivAt (fun t:ℝ=>fderiv ℝ (fun z=>(
      actualFrameResidualCoord432 W x u o i j imag (t • A,z))^2) (t • Z) e)
      (2*actualFrameResidualCoordTangent432 W A Z x u o i j imag*
        actualFrameResidualCoordTangent432 W 0 e x u o i j imag) 0:=by
  let r:=fun t:ℝ=>fun z:FrameVec I=>actualFrameResidualCoord432 W x u o i j imag (t • A,z)
  have hs:ContDiff ℝ ⊤ (Function.uncurry r):=
    (actualFrameResidualCoordSmooth432 W x u o i j imag).comp
      (((contDiff_fst : ContDiff ℝ ⊤ (Prod.fst : ℝ×FrameVec I→ℝ)).smul contDiff_const).prodMk contDiff_snd)
  have hr:∀t,DifferentiableAt ℝ (r t) (t • Z):=by
    intro t
    have hm:ContDiff ℝ ⊤ (fun z:FrameVec I=>(t,z)):=by fun_prop
    exact ((hs.comp hm).differentiable (by simp)) _
  have hread:∀t:ℝ,fderiv ℝ (r t) (t • Z) e=
      fderiv ℝ (Function.uncurry r) (t,t • Z) (0,e):=by
    intro t
    let P:FrameVec I→ℝ×FrameVec I:=fun z=>(t,z)
    let R:FrameVec I→L[ℝ](ℝ×FrameVec I):=
      (0:FrameVec I→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ (FrameVec I))
    have hP:HasFDerivAt P R (t • Z):=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have hd:HasFDerivAt (Function.uncurry r)
        (fderiv ℝ (Function.uncurry r) (t,t • Z)) (t,t • Z):=
      (hs.differentiable (by simp) _).hasFDerivAt
    have hc:=hd.comp (t • Z) hP
    exact congrArg (fun T:FrameVec I→L[ℝ]ℝ=>T e) hc.fderiv
  have hpartial:ContDiff ℝ ⊤ (fun t:ℝ=>fderiv ℝ (r t) (t • Z) e):=by
    simp_rw [hread]
    have hmap:ContDiff ℝ ⊤ (fun t:ℝ=>(t,t • Z)):=by fun_prop
    have hF:ContDiff ℝ ⊤ (fun t:ℝ=>fderiv ℝ (Function.uncurry r) (t,t • Z)):=
      (hs.fderiv_right (by simp)).comp hmap
    exact hF.clm_apply contDiff_const
  have hd:=actualZeroResidualGradientTangent432 r (fun t=>t • Z) e hr
    (by simpa [r] using actualFrameResidualCoordZero432 W x u o i j imag)
    _ (actualFrameResidualCoordLineTangent432 W A Z x u o i j imag)
    ((hpartial.differentiable (by simp)) 0)
  simpa [r,actualFrameResidualCoordSlotTangent432] using hd

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFrameResidualSquareSlotTangent432
