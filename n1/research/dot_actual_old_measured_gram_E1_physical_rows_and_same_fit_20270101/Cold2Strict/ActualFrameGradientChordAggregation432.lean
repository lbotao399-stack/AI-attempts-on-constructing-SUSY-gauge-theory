import ActualFramePhysicalResidualTangent432

/-! Actual complete pair gradient and mixed derivative assembled
from its literal residual square identities. The finite weights are
the original ordered pair weights, p0^-2 once. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

theorem actualFrameAffineDirectionalDerivative432 {E:Type}
    [NormedAddCommGroup E][NormedSpace ℝ E]
    (f:E→ℝ)(z e:E)(hf:DifferentiableAt ℝ f z):
    HasDerivAt (fun t:ℝ=>f (z+t • e)) (fderiv ℝ f z e) 0:=by
  have ht:HasDerivAt (fun t:ℝ=>z+t • e) e 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add z
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)

def actualFramePartialResidualSquare432 (W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z e:FrameVec I)
    (x u:I)(o:J)(p q:Fin 2)(imag:Bool):ℝ:=
  fderiv ℝ (fun z'=> (actualFrameResidualCoord432 W x u o p q imag (a,z'))^2) z e

def actualFrameDirectionalGradientChord432 (W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z e:FrameVec I):ℝ:=
  ((Fintype.card I:ℝ)^2)⁻¹*
    ∑x:I,∑u:I,∑o:J,W.weight o*((1/4:ℝ)*
      ∑p:Fin 2,∑q:Fin 2,
        (actualFramePartialResidualSquare432 W a z e x u o p q false+
         actualFramePartialResidualSquare432 W a z e x u o p q true))

theorem actualFramePartialResidualSquareLine432 (W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z e:FrameVec I)
    (x u:I)(o:J)(p q:Fin 2)(imag:Bool):
    HasDerivAt (fun t:ℝ=>(
      actualFrameResidualCoord432 W x u o p q imag (a,z+t • e))^2)
      (actualFramePartialResidualSquare432 W a z e x u o p q imag) 0:=by
  let F:=fun zz:FrameVec I=>(actualFrameResidualCoord432 W x u o p q imag (a,zz))^2
  have hm:ContDiff ℝ ⊤ (fun zz:FrameVec I=>(a,zz)):=by fun_prop
  have hF:ContDiff ℝ ⊤ F:=((actualFrameResidualCoordSmooth432 W x u o p q imag).comp hm).pow 2
  exact actualFrameAffineDirectionalDerivative432 F z e ((hF.differentiable (by simp)) z)

theorem actualFrameDirectionalGradientChordExact432 (W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z e:FrameVec I):
    fderiv ℝ (actualFrameObjective (fun _=>1) W a) z e=
      actualFrameDirectionalGradientChord432 W a z e:=by
  have hf:DifferentiableAt ℝ (actualFrameObjective (fun _=>1) W a) z:=
    (((actualOldFrameObjectiveSmooth432 (fun _=>1) W).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) z
  have h:=actualFrameAffineDirectionalDerivative432
    (actualFrameObjective (fun _=>1) W a) z e hf
  have hsum:HasDerivAt (fun t:ℝ=>actualFrameObjective (fun _=>1) W a (z+t • e))
      (actualFrameDirectionalGradientChord432 W a z e) 0:=by
    simp_rw [actualFrameObjectiveChordSquare432]
    unfold actualFrameDirectionalGradientChord432
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro x _
    apply HasDerivAt.fun_sum
    intro u _
    apply HasDerivAt.fun_sum
    intro o _
    apply HasDerivAt.const_mul
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro p _
    apply HasDerivAt.fun_sum
    intro q _
    exact (actualFramePartialResidualSquareLine432 W a z e x u o p q false).add
      (actualFramePartialResidualSquareLine432 W a z e x u o p q true)
  exact h.unique hsum

/-- Exact mixed Hessian contraction of the literal full objective.
The two directions are joint (A,Z) and pure frame slot e. -/
def actualFrameGradientMixedForm432 (W:ActualFramePairRoutes n I J)
    (A:ActualFrameInput n)(Z e:FrameVec I):ℝ:=
  ((Fintype.card I:ℝ)^2)⁻¹*
    ∑x:I,∑u:I,∑o:J,W.weight o*
      ∑c:Fin 3,actualFrameFullPairTangent432 W A Z x u o c*
        actualFrameFullPairTangent432 W 0 e x u o c

theorem actualFrameGradientMixedTangent432 (W:ActualFramePairRoutes n I J)
    (A:ActualFrameInput n)(Z e:FrameVec I):
    HasDerivAt (fun t:ℝ=>fderiv ℝ (actualFrameObjective (fun _=>1) W (t • A))
      (t • Z) e) (actualFrameGradientMixedForm432 W A Z e) 0:=by
  simp_rw [actualFrameDirectionalGradientChordExact432]
  unfold actualFrameDirectionalGradientChord432 actualFrameGradientMixedForm432
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro x _
  apply HasDerivAt.fun_sum
  intro u _
  apply HasDerivAt.fun_sum
  intro o _
  apply HasDerivAt.const_mul
  have h:HasDerivAt (fun t:ℝ=>(1/4:ℝ)*
      ∑p:Fin 2,∑q:Fin 2,
        (actualFramePartialResidualSquare432 W (t • A) (t • Z) e x u o p q false+
         actualFramePartialResidualSquare432 W (t • A) (t • Z) e x u o p q true))
      ((1/4:ℝ)*∑p:Fin 2,∑q:Fin 2,
        (2*actualFrameResidualCoordTangent432 W A Z x u o p q false*
          actualFrameResidualCoordTangent432 W 0 e x u o p q false+
         2*actualFrameResidualCoordTangent432 W A Z x u o p q true*
          actualFrameResidualCoordTangent432 W 0 e x u o p q true)) 0:=by
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum
    intro p _
    apply HasDerivAt.fun_sum
    intro q _
    exact (actualFrameResidualSquareSlotTangent432 W A Z e x u o p q false).add
      (actualFrameResidualSquareSlotTangent432 W A Z e x u o p q true)
  let v:=actualFrameFullPairTangent432 W A Z x u o
  let w:=actualFrameFullPairTangent432 W 0 e x u o
  have he:(1/4:ℝ)*∑p:Fin 2,∑q:Fin 2,
        (2*actualFrameResidualCoordTangent432 W A Z x u o p q false*
          actualFrameResidualCoordTangent432 W 0 e x u o p q false+
         2*actualFrameResidualCoordTangent432 W A Z x u o p q true*
          actualFrameResidualCoordTangent432 W 0 e x u o p q true)=
      ∑c:Fin 3,v c*w c:=by
    rw [←actualFrameLieFrobenius432]
    simp only [actualFrameResidualCoordTangent432,Bool.false_eq_true,if_false,if_true,v,w]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [he] at h
  exact h

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFrameGradientMixedTangent432
