import XuGap.ActualNativeBandSignWeight
import XuGap.ActualNativeSpinColorLift
namespace XuGap.ActualNativeQColor
noncomputable section
open scoped BigOperators
open XuGap.MagneticSpin947 XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativeBandSignConvolution XuGap.ActualNativeBandSignHaar
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeGlobalBand XuGap.ActualNativeGlobalOperator

abbrev SC:=SpinColor Spin
abbrev SOp:=Spin→L[ℂ]Spin
abbrev COp:=SC→L[ℂ]SC

def spinLiftCLM:SOp→L[ℂ]COp:=
  ({toFun:=spinLift
    map_add':=spinLift_add
    map_smul':=spinLift_smul}:SOp→ₗ[ℂ]COp).mkContinuous 1
    (fun A=>by simpa using spinLift_norm A)

theorem spinLiftCLM_apply (A:SOp):spinLiftCLM A=spinLift A:=rfl

theorem spinLiftCLM_norm:‖spinLiftCLM‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro A
  rw [spinLiftCLM_apply,one_mul]
  exact spinLift_norm A

def QColor (k:ℕ) (r:HIndex):COp:=spinLift (QOp k r)

theorem QColor_norm (k:ℕ) (r:HIndex):‖QColor k r‖≤‖QOp k r‖:=spinLift_norm _

theorem QColor_summable (k:ℕ):Summable (fun r:HIndex=>‖QColor k r‖):=
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (QColor_norm k) (QOp_summable k)

theorem QColor_convolution (k:ℕ) (n:HIndex):
    (∑' r:HIndex,QColor k r*QColor k (n-r))=if n=0 then 1 else 0:=by
  let C:=∑' r:HIndex,‖QOp k r‖
  have hs:Summable (fun r:HIndex=>QOp k r*QOp k (n-r)):=by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun r=>?_) ((QOp_summable k).mul_right C)
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((QOp_summable k).le_tsum (n-r) (fun _ _=>norm_nonneg _)) (norm_nonneg _))
  have h:HasSum (fun r:HIndex=>QOp k r*QOp k (n-r)) (if n=0 then 1 else 0):=by
    rw [←QOp_convolution k n]
    exact hs.hasSum
  have h' := spinLiftCLM.hasSum h
  simp only [Function.comp_def,spinLiftCLM_apply,spinLift_mul] at h'
  by_cases hn:n=0 <;> simp [QColor,hn,spinLift_one,spinLift_zero] at h' ⊢ <;> exact h'.tsum_eq

theorem QColor_weighted_summable (k m:ℕ):
    Summable (fun r:HIndex=>(1+indexLength r)^m*Real.exp ((globalWidth/4)*indexLength r)*‖QColor k r‖):=by
  apply Summable.of_nonneg_of_le (fun r=>by
    have h:0 ≤ indexLength r:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
    positivity) (fun r=>?_) (QOp_weighted_summable k m)
  have h:0 ≤ indexLength r:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  exact mul_le_mul_of_nonneg_left (QColor_norm k r) (by positivity)

theorem QColor_weighted_uniform (k m:ℕ):
    (∑' r:HIndex,(1+indexLength r)^m*Real.exp ((globalWidth/4)*indexLength r)*‖QColor k r‖)≤
      32*globalBound*(∑' z:ActualMagneticStripMoments.Displacement,
        (1+ActualMagneticStripMoments.length z)^m*Real.exp (-(globalWidth/2-globalWidth/4)*ActualMagneticStripMoments.length z))+1:=by
  refine ((QColor_weighted_summable k m).tsum_le_tsum (fun r=>?_) (QOp_weighted_summable k m)).trans
    (QOp_weighted_uniform k m)
  have h:0 ≤ indexLength r:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  exact mul_le_mul_of_nonneg_left (QColor_norm k r) (by positivity)

theorem QColor_commute_color (k:ℕ) (r:HIndex) (B:Matrix (Fin 3) (Fin 3) ℂ):
    Commute (colorLift B:COp) (QColor k r):=(spin_color_commute (QOp k r) B).symm

end
end XuGap.ActualNativeQColor
#print axioms XuGap.ActualNativeQColor.spinLiftCLM_apply
#print axioms XuGap.ActualNativeQColor.spinLiftCLM_norm
#print axioms XuGap.ActualNativeQColor.QColor_norm
#print axioms XuGap.ActualNativeQColor.QColor_summable
#print axioms XuGap.ActualNativeQColor.QColor_convolution
#print axioms XuGap.ActualNativeQColor.QColor_weighted_summable
#print axioms XuGap.ActualNativeQColor.QColor_weighted_uniform
#print axioms XuGap.ActualNativeQColor.QColor_commute_color
