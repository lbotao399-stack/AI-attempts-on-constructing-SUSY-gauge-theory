import OriginalActualFramePairSiteJets851
import Mathlib.Tactic

/-! Whole original protected frame: actual physical weighted pair
objective, its exact coordinate Hessian, scaled mean-zero completion,
and the inverse source from the actual local chart. -/
namespace XuGap.ActualFramePhysicalPair851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualFrameSqrtChart851
 ActualFrameHessianPrice851 ActualRowColQuadratic851 ActualFrameRowMinimizer851
open scoped BigOperators Matrix
noncomputable section
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

def physicalFrameObjective (W:I→I→J→SU2)(w:J→ℝ)(z:I→ZVec):ℝ:=
  ((Fintype.card I:ℝ)^2)⁻¹*∑x:I,∑y:I,∑o:J,w o*physicalSitePair (W x y o) z x y

def physicalFrameGradient (W:I→I→J→SU2)(w:J→ℝ)(z:I→ZVec)(u:Slot I):ℝ:=
  ((Fintype.card I:ℝ)^2)⁻¹*∑x:I,∑y:I,∑o:J,w o*physicalSiteGrad (W x y o) z x y u

def physicalFrameHessian (W:I→I→J→SU2)(w:J→ℝ)(z:I→ZVec):Matrix (Slot I) (Slot I) ℝ:=
  fun u v=>((Fintype.card I:ℝ)^2)⁻¹*∑x:I,∑y:I,∑o:J,w o*physicalSiteHessian (W x y o) z x y u v

omit [Nonempty I] in theorem physicalFrameObjectiveRead (W:I→I→J→SU2)(w:J→ℝ)(z:I→ZVec)
    (hz:∀i,squareSum (z i)<1)(hself:∀x o,W x x o=1):
    physicalFrameObjective W w z=((Fintype.card I:ℝ)^2)⁻¹*totalCost W w (fun i=>nativeChartGroup (z i) (hz i))/2:=by
  unfold physicalFrameObjective totalCost
  simp_rw [actualSitePairRead W w z hz hself]
  simp_rw [←Finset.sum_div]
  ring

omit [Nonempty I] in theorem physicalFrameGradientExact (W:I→I→J→SU2)(w:J→ℝ)(z:I→ZVec)(u:Slot I)
    (hz:∀i,squareSum (z i)<1):
    HasDerivAt (fun t=>physicalFrameObjective W w (siteShift z u t))
      (physicalFrameGradient W w z u) 0:=by
  unfold physicalFrameObjective physicalFrameGradient
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro x _
  apply HasDerivAt.fun_sum
  intro y _
  apply HasDerivAt.fun_sum
  intro o _
  exact (actualSiteGrad (W x y o) z x y u hz).const_mul (w o)

omit [Nonempty I] in theorem physicalFrameHessianExact (W:I→I→J→SU2)(w:J→ℝ)(z:I→ZVec)(u v:Slot I)
    (hz:∀i,squareSum (z i)<1):
    HasDerivAt (fun t=>physicalFrameGradient W w (siteShift z v t) u)
      (physicalFrameHessian W w z u v) 0:=by
  unfold physicalFrameGradient physicalFrameHessian
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro x _
  apply HasDerivAt.fun_sum
  intro y _
  apply HasDerivAt.fun_sum
  intro o _
  exact (actualSiteHessian (W x y o) z x y u v hz).const_mul (w o)

theorem flatPairGlobalSum (u v:Slot I):
    (∑x:I,∑y:I,flatPairEntry x y u v)=
      (2*(Fintype.card I:ℝ))*meanP u v:=by
  unfold flatPairEntry meanP meanZeroProjector
  by_cases h:u.2=v.2
  · simp only [h,if_true,one_mul]
    let a:I→ℝ:=fun x=>if u.1=x then 1 else 0
    let b:I→ℝ:=fun x=>if v.1=x then 1 else 0
    change (∑x:I,∑y:I,(a x-a y)*(b x-b y))=
      2*(Fintype.card I:ℝ)*((if u.1=v.1 then 1 else 0)-(Fintype.card I:ℝ)⁻¹)
    have ha:∑x:I,a x=1:=by simp [a]
    have hb:∑x:I,b x=1:=by simp [b]
    have hab:∑x:I,a x*b x=(if u.1=v.1 then 1 else 0):=by simp [a,b,eq_comm]
    have hp:(Fintype.card I:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
    calc
      _=∑x:I,∑y:I,(a x*b x-a x*b y-(a y*b x)+a y*b y):=by
        apply Finset.sum_congr rfl;intro x _
        apply Finset.sum_congr rfl;intro y _;ring
      _=(Fintype.card I:ℝ)*∑x:I,a x*b x-(∑x:I,a x)*(∑y:I,b y)-
           (∑x:I,b x)*(∑y:I,a y)+(Fintype.card I:ℝ)*∑x:I,a x*b x:=by
        simp_rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
          ←Finset.mul_sum,←Finset.sum_mul]
        rw [←Finset.mul_sum,Finset.card_univ]
        ring
      _=_:=by rw [ha,hb,hab];field_simp;ring
  · simp [h]

theorem actualScaledFrameHessian (W:I→I→J→SU2)(w:J→ℝ)(z:I→ZVec)(hsw:∑o,w o=1):
    (Fintype.card I:ℝ)•physicalFrameHessian W w z=
      2•meanP+scaledPairErr (physicalAveragePairErr W w z):=by
  ext u v
  let p:ℝ:=Fintype.card I
  have hp:p≠0:=by dsimp [p];exact_mod_cast Fintype.card_ne_zero
  rw [two_nsmul,Matrix.add_apply,Matrix.add_apply]
  unfold physicalFrameHessian scaledPairErr pairError
  simp only [Matrix.smul_apply,smul_eq_mul]
  rw [←two_mul (meanP u v)]
  change p*((p^2)⁻¹*∑x:I,∑y:I,∑o:J,w o*physicalSiteHessian (W x y o) z x y u v)=
    2*meanP u v+p*((p^2)⁻¹*∑x:I,∑y:I,physicalAveragePairErr W w z x y u v)
  have hterm (x y:I):(∑o:J,w o*physicalSiteHessian (W x y o) z x y u v)=
      flatPairEntry x y u v+physicalAveragePairErr W w z x y u v:=by
    unfold physicalSiteHessian physicalAveragePairErr
    simp_rw [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hsw,one_mul]
  simp_rw [hterm,Finset.sum_add_distrib]
  rw [flatPairGlobalSum]
  change p*((p^2)⁻¹*(2*p*meanP u v+_))=_
  field_simp

theorem actualProjectedFrameCompletion (W:I→I→J→SU2)(w:J→ℝ)(z:I→ZVec)(hsw:∑o,w o=1):
    meanP*((Fintype.card I:ℝ)•physicalFrameHessian W w z)*meanP+
        2•((1:Matrix (Slot I) (Slot I) ℝ)-meanP)=
      actualFrameHessian (physicalAveragePairErr W w z):=by
  rw [actualScaledFrameHessian W w z hsw]
  unfold actualFrameHessian projectedErr
  rw [Matrix.mul_add,Matrix.add_mul,mul_smul_comm,smul_mul_assoc,meanPIdempotent,meanPIdempotent]
  module

end
end XuGap.ActualFramePhysicalPair851
#print axioms XuGap.ActualFramePhysicalPair851.physicalFrameObjectiveRead
#print axioms XuGap.ActualFramePhysicalPair851.physicalFrameGradientExact
#print axioms XuGap.ActualFramePhysicalPair851.physicalFrameHessianExact
#print axioms XuGap.ActualFramePhysicalPair851.flatPairGlobalSum
#print axioms XuGap.ActualFramePhysicalPair851.actualScaledFrameHessian
#print axioms XuGap.ActualFramePhysicalPair851.actualProjectedFrameCompletion
