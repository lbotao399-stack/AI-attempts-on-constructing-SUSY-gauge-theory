import ActualOldFrameExpGroupCore432
import ActualOldFrameObjectiveGauge432

/-! Exact square residual for the current exponential-coordinate
complete pair objective. This permits the mixed physical Hessian
at flat to be computed from first tangents only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

def actualFrameStepGroup432 (U:Config n)(a:ActualFrameInput n)(x:Site n):Step→SU2
  | .inl j=>actualFrameExpGroup (fun c=>a ((x,j),c))*U (x,j)
  | .inr j=>(U (retreat x j,j))⁻¹*actualFrameExpGroup (fun c=>-a ((retreat x j,j),c))

def actualFramePathGroup432 (U:Config n)(a:ActualFrameInput n)(x:Site n):List Step→SU2
  | []=>1
  | s::p=>actualFrameStepGroup432 U a x s*actualFramePathGroup432 U a (stepEnd x s) p

theorem actualFrameStepGroupRead432 (U:Config n)(a:ActualFrameInput n)(x:Site n)(s:Step):
    fundamental (actualFrameStepGroup432 U a x s)=actualFrameStepMatrix U a x s:=by
  cases s <;> simp [actualFrameStepGroup432,actualFrameStepMatrix,fund_mul,
    actualFrameExpGroupMatrix]

theorem actualFramePathGroupRead432 (U:Config n)(a:ActualFrameInput n)(x:Site n)(p:List Step):
    fundamental (actualFramePathGroup432 U a x p)=actualFramePathMatrix U a x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp [actualFramePathGroup432,actualFramePathMatrix,fund_mul,
      actualFrameStepGroupRead432,ih]

variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
def actualFrameFullPairGroup432 (U:Config n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z:FrameVec I)(x u:I)(o:J):SU2:=
  actualFrameExpGroup (fun c=>z (x,c))*
    (actualFramePathGroup432 U a W.root (W.preliminary x)*
     actualFramePathGroup432 U a (W.site x) (W.pair x u o)*
     actualFramePathGroup432 U a (endSigned W.root (W.preliminary u))
       (reverseGaugeRoute (W.preliminary u)))*
    actualFrameExpGroup (fun c=>-z (u,c))

def actualFrameFullPairMatrix432 (U:Config n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z:FrameVec I)(x u:I)(o:J):Mat2:=
  actualFrameExp (fun c=>z (x,c))*actualFramePairMatrix U W a x u o*
    actualFrameExp (fun c=>-z (u,c))

theorem actualFrameFullPairGroupRead432 (U:Config n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z:FrameVec I)(x u:I)(o:J):
    fundamental (actualFrameFullPairGroup432 U W a z x u o)=
      actualFrameFullPairMatrix432 U W a z x u o:=by
  simp [actualFrameFullPairGroup432,actualFrameFullPairMatrix432,actualFramePairMatrix,
    fund_mul,actualFrameExpGroupMatrix,actualFramePathGroupRead432]

/-- Exact normalized scalar cost in the actual coordinates from
the unitary column norm, not an assumed approximation. -/
theorem actualFrameUnitaryChordSquare432 (g:SU2):
    (1-(1/2:ℝ)*traceReal (fundamental g))=
      (1/4:ℝ)*∑i:Fin 2,∑j:Fin 2,
        (((fundamental g-(1:Mat2)) i j).re^2+
         ((fundamental g-(1:Mat2)) i j).im^2):=by
  let U:=fundamental g
  have hg:star U*U=1:=by
    dsimp [U]
    rw [←fund_inv,←fund_mul,inv_mul_cancel]
    rfl
  have h0:=congrArg (fun M:Mat2=>(M 0 0).re) hg
  have h1:=congrArg (fun M:Mat2=>(M 1 1).re) hg
  change (1-(1/2:ℝ)*traceReal U)=_
  simp [Matrix.mul_apply,Fin.sum_univ_two,Complex.add_re,Complex.mul_re,
    Matrix.star_apply,Complex.conj_re,Complex.conj_im] at h0 h1
  simp [U,traceReal,Matrix.trace,Fin.sum_univ_two,Matrix.sub_apply,
    Complex.sub_re,Complex.sub_im,Matrix.one_apply]
  nlinarith [h0,h1]

theorem actualFrameObjectiveChordSquare432
    (U:Config n)(W:ActualFramePairRoutes n I J)(a:ActualFrameInput n)(z:FrameVec I):
    actualFrameObjective U W a z=
      ((Fintype.card I:ℝ)^2)⁻¹*
        ∑x:I,∑u:I,∑o:J,W.weight o*((1/4:ℝ)*
          ∑i:Fin 2,∑j:Fin 2,
            (((actualFrameFullPairMatrix432 U W a z x u o-(1:Mat2)) i j).re^2+
             ((actualFrameFullPairMatrix432 U W a z x u o-(1:Mat2)) i j).im^2)):=by
  unfold actualFrameObjective
  apply congrArg (fun t:ℝ=>((Fintype.card I:ℝ)^2)⁻¹*t)
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro o _
  change W.weight o*(1-(1/2:ℝ)*traceReal
    (actualFrameFullPairMatrix432 U W a z x u o))=_
  rw [←actualFrameFullPairGroupRead432,actualFrameUnitaryChordSquare432]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFrameObjectiveChordSquare432
