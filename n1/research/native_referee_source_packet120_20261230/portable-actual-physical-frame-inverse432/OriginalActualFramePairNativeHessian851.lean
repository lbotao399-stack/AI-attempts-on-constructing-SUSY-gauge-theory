import OriginalActualFramePairError851
import OriginalActualFrameInverse851
import Mathlib.Tactic

/-! The literal original transported pair Hessian difference is
supported on its two physical endpoints. Average all actual path
orders with the original probability weights before the patch
sum. This supplies the numerical pair premise of the already
verified protected frame inverse. -/
namespace XuGap.ActualFramePhysicalPair851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualFrameSqrtChart851
 ActualFrameHessianPrice851 ActualRowColQuadratic851
open scoped BigOperators
noncomputable section
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

def physicalSinglePairErr (W:SU2)(z:I→ZVec)(x y:I)(u v:Slot I):ℝ:=
  if x=y then 0 else
    if u.1=x then
      if v.1=x then pairHessianLL W (z x) (z y) u.2 v.2-(if u.2=v.2 then 1 else 0)
      else if v.1=y then pairHessianLR W (z x) (z y) u.2 v.2+(if u.2=v.2 then 1 else 0)
      else 0
    else if u.1=y then
      if v.1=x then pairHessianLR W (z x) (z y) v.2 u.2+(if u.2=v.2 then 1 else 0)
      else if v.1=y then pairHessianRR W (z x) (z y) u.2 v.2-(if u.2=v.2 then 1 else 0)
      else 0
    else 0

omit [Fintype I] [Nonempty I] in theorem physicalSingleErrSupport (W:SU2)(z:I→ZVec)(x y:I)(u v:Slot I)
    (hx:u.1≠x)(hy:u.1≠y):physicalSinglePairErr W z x y u v=0:=by simp [physicalSinglePairErr,hx,hy]

theorem chartDDSymmetric (z:ZVec)(j k:Fin 3):chartDD z j k=chartDD z k j:=by
  funext i
  refine Fin.cases ?_ (fun l=>?_) i
  · simp [chartDD,qScalarDD,eq_comm,mul_comm]
  · rfl

theorem pairLLSymm (W:SU2)(z w:ZVec)(j k:Fin 3):
    pairHessianLL W z w j k=pairHessianLL W z w k j:=by
  unfold pairHessianLL
  rw [chartDDSymmetric z j k]

theorem pairRRSymm (W:SU2)(z w:ZVec)(j k:Fin 3):
    pairHessianRR W z w j k=pairHessianRR W z w k j:=by
  unfold pairHessianRR
  rw [chartDDSymmetric w j k]

omit [Fintype I] [Nonempty I] in theorem physicalSingleErrSymm (W:SU2)(z:I→ZVec)(x y:I)(u v:Slot I):
    physicalSinglePairErr W z x y u v=physicalSinglePairErr W z x y v u:=by
  unfold physicalSinglePairErr
  split
  · rfl
  · by_cases hux:u.1=x <;> by_cases huy:u.1=y <;>
      by_cases hvx:v.1=x <;> by_cases hvy:v.1=y
    all_goals simp [hux,huy,hvx,hvy,pairLLSymm,pairRRSymm,eq_comm]
    all_goals aesop

omit [Fintype I] [Nonempty I] in theorem physicalSingleErrEntry (W:SU2)(z:I→ZVec)(δ:ℝ)
    (hδ:0≤δ)(hs:δ≤1/8)(hW:chord W≤δ)(hz:∀i k,|z i k|≤δ)
    (x y:I)(u v:Slot I):|physicalSinglePairErr W z x y u v|≤
      (if v.1=x then 160*δ else 0)+(if v.1=y then 160*δ else 0):=by
  have hLL:=actualPairLLPrice W δ hδ hs hW (z x) (z y) (hz x) (hz y) u.2 v.2
  have hLR:=actualPairLRPrice W δ hδ hs hW (z x) (z y) (hz x) (hz y) u.2 v.2
  have hRL:=actualPairLRPrice W δ hδ hs hW (z x) (z y) (hz x) (hz y) v.2 u.2
  have hRR:=actualPairRRPrice W δ hδ hs hW (z x) (z y) (hz x) (hz y) u.2 v.2
  rw [sub_neg_eq_add] at hLR hRL
  unfold physicalSinglePairErr
  by_cases hxy:x=y
  · subst y
    simp only [if_true,abs_zero]
    split_ifs <;> linarith
  · by_cases hux:u.1=x <;> by_cases huy:u.1=y <;>
      by_cases hvx:v.1=x <;> by_cases hvy:v.1=y
    all_goals simp [hxy,hux,huy,hvx,hvy,eq_comm] at *
    all_goals linarith

omit [Nonempty I] in theorem physicalSingleErrRow (W:SU2)(z:I→ZVec)(δ:ℝ)
    (hδ:0≤δ)(hs:δ≤1/8)(hW:chord W≤δ)(hz:∀i k,|z i k|≤δ)
    (x y:I)(u:Slot I):∑v:Slot I,|physicalSinglePairErr W z x y u v|≤960*δ:=by
  calc
    _≤∑v:Slot I,((if v.1=x then 160*δ else 0)+(if v.1=y then 160*δ else 0)):=
      Finset.sum_le_sum fun v _=>physicalSingleErrEntry W z δ hδ hs hW hz x y u v
    _=_:=by
      rw [Finset.sum_add_distrib]
      have h (a:I):(∑ v:Slot I,if v.1=a then 160*δ else 0)=480*δ:=by
        rw [Fintype.sum_prod_type]
        change (∑ x:I,∑ _k:Fin 3,if x=a then 160*δ else 0)=480*δ
        calc
          _=∑ x:I,if x=a then 480*δ else 0:=by
            apply Finset.sum_congr rfl;intro x _
            by_cases hx:x=a
            · simp [hx];ring
            · simp [hx]
          _=_:=by simp
      rw [h x,h y]
      ring

def physicalAveragePairErr (W:I→I→J→SU2)(w:J→ℝ)(z:I→ZVec)(x y:I)(u v:Slot I):ℝ:=
  ∑ o:J,w o*physicalSinglePairErr (W x y o) z x y u v

omit [Fintype I] [Nonempty I] in theorem physicalAverageErrSupport (W:I→I→J→SU2)(w:J→ℝ)(z:I→ZVec)
    (x y:I)(u v:Slot I)(hx:u.1≠x)(hy:u.1≠y):physicalAveragePairErr W w z x y u v=0:=by
  simp [physicalAveragePairErr,physicalSingleErrSupport _ _ _ _ _ _ hx hy]

omit [Fintype I] [Nonempty I] in theorem physicalAverageErrSymm (W:I→I→J→SU2)(w:J→ℝ)(z:I→ZVec)
    (x y:I)(u v:Slot I):physicalAveragePairErr W w z x y u v=physicalAveragePairErr W w z x y v u:=by
  unfold physicalAveragePairErr
  exact Finset.sum_congr rfl (fun o _=>by rw [physicalSingleErrSymm (W x y o) z x y u v])

omit [Nonempty I] in theorem physicalAverageErrRow (W:I→I→J→SU2)(w:J→ℝ)(z:I→ZVec)(δ:ℝ)
    (hδ:0≤δ)(hs:δ≤1/8)(hW:∀x y o,chord (W x y o)≤δ)(hz:∀i k,|z i k|≤δ)
    (hw:∀o,0≤w o)(hsw:∑o,w o=1)(x y:I)(u:Slot I):
    ∑v:Slot I,|physicalAveragePairErr W w z x y u v|≤960*δ:=by
  unfold physicalAveragePairErr
  calc
    _≤∑v:Slot I,∑o:J,w o*|physicalSinglePairErr (W x y o) z x y u v|:=by
      apply Finset.sum_le_sum;intro v _
      have hh:=norm_sum_le Finset.univ (fun o:J=>w o*physicalSinglePairErr (W x y o) z x y u v)
      simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw _)] using hh
    _=∑o:J,w o*(∑v:Slot I,|physicalSinglePairErr (W x y o) z x y u v|):=by
      rw [Finset.sum_comm];simp_rw [←Finset.mul_sum]
    _≤∑o:J,w o*(960*δ):=by
      apply Finset.sum_le_sum;intro o _
      exact mul_le_mul_of_nonneg_left (physicalSingleErrRow (W x y o) z δ hδ hs (hW x y o) hz x y u) (hw o)
    _=_:=by rw [←Finset.sum_mul,hsw,one_mul]

theorem actualPhysicalFrameInverse (W:I→I→J→SU2)(w:J→ℝ)(z:I→ZVec)(δ:ℝ)
    (hδ:0≤δ)(hs:δ≤1/8)(hsmall:3840*δ<1)
    (hW:∀x y o,chord (W x y o)≤δ)(hz:∀i k,|z i k|≤δ)
    (hw:∀o,0≤w o)(hsw:∑o,w o=1):
    rowCap (actualFrameHessian (physicalAveragePairErr W w z))⁻¹ ((2-7680*δ)⁻¹) ∧
    colCap (actualFrameHessian (physicalAveragePairErr W w z))⁻¹ ((2-7680*δ)⁻¹):=by
  have h:=actualFrameInverseCaps (physicalAveragePairErr W w z) (960*δ) (by positivity)
    (by linarith) (physicalAverageErrRow W w z δ hδ hs hW hz hw hsw)
    (physicalAverageErrSupport W w z) (physicalAverageErrSymm W w z)
  convert h using 1 <;> ring

end
end XuGap.ActualFramePhysicalPair851
#print axioms XuGap.ActualFramePhysicalPair851.physicalSingleErrSymm
#print axioms XuGap.ActualFramePhysicalPair851.physicalSingleErrEntry
#print axioms XuGap.ActualFramePhysicalPair851.physicalSingleErrRow
#print axioms XuGap.ActualFramePhysicalPair851.physicalAverageErrRow
#print axioms XuGap.ActualFramePhysicalPair851.actualPhysicalFrameInverse
