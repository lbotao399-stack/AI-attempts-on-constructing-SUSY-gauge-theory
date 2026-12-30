import OriginalActualFramePairJets851
import Mathlib.Tactic

/-! The actual two-endpoint quaternion Hessian on the small
protected frame chart has a volume-independent entry error.
All chart derivatives are the preceding literal ones. -/
namespace XuGap.ActualFramePhysicalPair851
open ActualFiniteSU2OverlapU01 ActualNativeQuaternionChord851
 ActualNativeCurvatureChord851 ActualFrameSqrtChart851
open scoped Matrix BigOperators
noncomputable section

def chartFlat:Fin 4→ℝ:=Fin.cases 1 (fun _=>0)
def chartDFlat (j:Fin 3):Fin 4→ℝ:=Fin.cases 0 (fun i=>if i=j then 1 else 0)
def chartDDFlat (j k:Fin 3):Fin 4→ℝ:=Fin.cases (-(if j=k then 1 else 0)) (fun _=>0)

theorem chartFlatCap (i:Fin 4):|chartFlat i|≤1:=by refine Fin.cases ?_ (fun _=>?_) i <;> norm_num [chartFlat]
theorem chartDFlatCap (j:Fin 3)(i:Fin 4):|chartDFlat j i|≤1:=by refine Fin.cases ?_ (fun k=>?_) i <;> simp [chartDFlat];split <;> norm_num
theorem chartDDFlatCap (j k:Fin 3)(i:Fin 4):|chartDDFlat j k i|≤1:=by refine Fin.cases ?_ (fun l=>?_) i <;> simp [chartDDFlat];split <;> norm_num

theorem chartReadErr (z:ZVec)(δ:ℝ)(hδ:0≤δ)(hsmall:δ≤1/8)(hz:∀i,|z i|≤δ)(i:Fin 4):
    |chartRead z i-chartFlat i|≤2*δ:=by
  refine Fin.cases ?_ (fun k=>?_) i
  · change |qScalar z-1|≤_
    obtain ⟨_,_,hh⟩:=scalarChartBounds z δ hδ hsmall hz
    exact hh.trans (by nlinarith)
  · change |z k-0|≤_
    rw [sub_zero]
    exact (hz k).trans (by linarith)

theorem chartDErr (z:ZVec)(δ:ℝ)(hδ:0≤δ)(hsmall:δ≤1/8)(hz:∀i,|z i|≤δ)(j:Fin 3)(i:Fin 4):
    |chartD z j i-chartDFlat j i|≤2*δ:=by
  refine Fin.cases ?_ (fun k=>?_) i
  · simpa [chartD,chartDFlat] using actualScalarFirstPrice z δ hδ hsmall hz j
  · simp [chartD,chartDFlat,hδ]

theorem chartDDErr (z:ZVec)(δ:ℝ)(hδ:0≤δ)(hsmall:δ≤1/8)(hz:∀i,|z i|≤δ)(j k:Fin 3)(i:Fin 4):
    |chartDD z j k i-chartDDFlat j k i|≤2*δ:=by
  refine Fin.cases ?_ (fun l=>?_) i
  · change |qScalarDD z j k-(-(if j=k then 1 else 0))|≤_
    rw [sub_neg_eq_add]
    exact (actualScalarSecondPrice z δ hδ hsmall hz j k).trans (by nlinarith)
  · simp [chartDD,chartDDFlat,hδ]

theorem chartActualCap (a a0:Fin 4→ℝ)(δ:ℝ)(hsmall:δ≤1/8)
    (h0:∀i,|a0 i|≤1)(h:∀i,|a i-a0 i|≤2*δ)(i:Fin 4): |a i|≤2:=by
  calc
    _=|(a i-a0 i)+a0 i|:=by rw [sub_add_cancel]
    _≤|a i-a0 i|+|a0 i|:=abs_add_le _ _
    _≤2:=by linarith [h i,h0 i]

theorem tripleErr (c c0 a a0 b b0 δ:ℝ)(hδ:0≤δ)
    (hc:|c-c0|≤δ)(hc0:|c0|≤1)(ha:|a|≤2)(ha0:|a0|≤1)
    (hd:|a-a0|≤2*δ)(hb:|b|≤2)(he:|b-b0|≤2*δ):
    |c*a*b-c0*a0*b0|≤10*δ:=by
  rw [show c*a*b-c0*a0*b0=(c-c0)*a*b+c0*(a-a0)*b+c0*a0*(b-b0) by ring]
  calc
    _≤|(c-c0)*a*b+c0*(a-a0)*b|+|c0*a0*(b-b0)|:=abs_add_le _ _
    _≤|(c-c0)*a*b|+|c0*(a-a0)*b|+|c0*a0*(b-b0)|:=by
      linarith [abs_add_le ((c-c0)*a*b) (c0*(a-a0)*b)]
    _≤δ*2*2+1*(2*δ)*2+1*1*(2*δ):=by
      simp_rw [abs_mul]
      gcongr
    _=_:=by ring

def flatBilinear (a b:Fin 4→ℝ):ℝ:=∑ i:Fin 4, a i*b i

theorem flatBilinearMatrix (a b:Fin 4→ℝ):
    flatBilinear a b=∑ i:Fin 4,∑ j:Fin 4,(1:Matrix (Fin 4) (Fin 4) ℝ) i j*a j*b i:=by
  unfold flatBilinear
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.one_apply,ite_mul,Finset.sum_ite_eq]

theorem pairBilinearErr (W:SU2)(δ:ℝ)(hδ:0≤δ)(hsmall:δ≤1/8)(hW:chord W≤δ)
    (a a0 b b0:Fin 4→ℝ)(ha0:∀i,|a0 i|≤1)(hb0:∀i,|b0 i|≤1)
    (ha:∀i,|a i-a0 i|≤2*δ)(hb:∀i,|b i-b0 i|≤2*δ):
    |pairBilinear W a b-flatBilinear a0 b0|≤160*δ:=by
  rw [flatBilinearMatrix]
  unfold pairBilinear
  rw [←Finset.sum_sub_distrib]
  simp_rw [←Finset.sum_sub_distrib]
  calc
    _≤∑ i:Fin 4,|(∑ j:Fin 4,(rightQuaternionMatrix W i j*a j*b i-(1:Matrix (Fin 4) (Fin 4) ℝ) i j*a0 j*b0 i))|:=by
      simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i:Fin 4=>∑ j:Fin 4,
        (rightQuaternionMatrix W i j*a j*b i-(1:Matrix (Fin 4) (Fin 4) ℝ) i j*a0 j*b0 i))
    _≤∑ i:Fin 4,∑ j:Fin 4,|rightQuaternionMatrix W i j*a j*b i-(1:Matrix (Fin 4) (Fin 4) ℝ) i j*a0 j*b0 i|:=by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun j:Fin 4=>
        rightQuaternionMatrix W i j*a j*b i-(1:Matrix (Fin 4) (Fin 4) ℝ) i j*a0 j*b0 i)
    _≤∑ _i:Fin 4,∑ _j:Fin 4,10*δ:=by
      apply Finset.sum_le_sum;intro i _
      apply Finset.sum_le_sum;intro j _
      exact tripleErr _ _ _ _ _ _ _ hδ (rightQuaternionWeak W δ hδ hW i j)
        (by simp [Matrix.one_apply];split <;> norm_num)
        (chartActualCap a a0 δ hsmall ha0 ha j) (ha0 j) (ha j)
        (chartActualCap b b0 δ hsmall hb0 hb i) (hb i)
    _=_:=by simp [nsmul_eq_mul];ring

theorem pairFlatLL (j k:Fin 3):
    -flatBilinear (chartDDFlat j k) chartFlat=(if j=k then 1 else 0):=by
  unfold flatBilinear
  rw [Fin.sum_univ_succ]
  simp [chartDDFlat,chartFlat]

theorem pairFlatRR (j k:Fin 3):
    -flatBilinear chartFlat (chartDDFlat j k)=(if j=k then 1 else 0):=by
  unfold flatBilinear
  rw [Fin.sum_univ_succ]
  simp [chartDDFlat,chartFlat]

theorem pairFlatLR (j k:Fin 3):
    -flatBilinear (chartDFlat j) (chartDFlat k)=-(if j=k then 1 else 0):=by
  unfold flatBilinear
  rw [Fin.sum_univ_succ]
  simp only [chartDFlat,Fin.cases_zero,Fin.cases_succ,zero_mul,zero_add]
  have h:(∑ i:Fin 3,(if i=j then (1:ℝ) else 0)*(if i=k then 1 else 0))=(if j=k then 1 else 0):=by
    simp [eq_comm]
  rw [h]

theorem actualPairLLPrice (W:SU2)(δ:ℝ)(hδ:0≤δ)(hs:δ≤1/8)(hW:chord W≤δ)
    (z w:ZVec)(hz:∀i,|z i|≤δ)(hw:∀i,|w i|≤δ)(j k:Fin 3):
    |pairHessianLL W z w j k-(if j=k then 1 else 0)|≤160*δ:=by
  rw [←pairFlatLL]
  unfold pairHessianLL
  rw [neg_sub_neg,abs_sub_comm]
  exact pairBilinearErr W δ hδ hs hW _ _ _ _ (chartDDFlatCap j k) chartFlatCap
    (chartDDErr z δ hδ hs hz j k) (chartReadErr w δ hδ hs hw)

theorem actualPairLRPrice (W:SU2)(δ:ℝ)(hδ:0≤δ)(hs:δ≤1/8)(hW:chord W≤δ)
    (z w:ZVec)(hz:∀i,|z i|≤δ)(hw:∀i,|w i|≤δ)(j k:Fin 3):
    |pairHessianLR W z w j k-(-(if j=k then 1 else 0))|≤160*δ:=by
  rw [←pairFlatLR]
  unfold pairHessianLR
  rw [neg_sub_neg,abs_sub_comm]
  exact pairBilinearErr W δ hδ hs hW _ _ _ _ (chartDFlatCap j) (chartDFlatCap k)
    (chartDErr z δ hδ hs hz j) (chartDErr w δ hδ hs hw k)

theorem actualPairRRPrice (W:SU2)(δ:ℝ)(hδ:0≤δ)(hs:δ≤1/8)(hW:chord W≤δ)
    (z w:ZVec)(hz:∀i,|z i|≤δ)(hw:∀i,|w i|≤δ)(j k:Fin 3):
    |pairHessianRR W z w j k-(if j=k then 1 else 0)|≤160*δ:=by
  rw [←pairFlatRR]
  unfold pairHessianRR
  rw [neg_sub_neg,abs_sub_comm]
  exact pairBilinearErr W δ hδ hs hW _ _ _ _ chartFlatCap (chartDDFlatCap j k)
    (chartReadErr z δ hδ hs hz) (chartDDErr w δ hδ hs hw j k)

end
end XuGap.ActualFramePhysicalPair851
#print axioms XuGap.ActualFramePhysicalPair851.chartReadErr
#print axioms XuGap.ActualFramePhysicalPair851.chartDErr
#print axioms XuGap.ActualFramePhysicalPair851.chartDDErr
#print axioms XuGap.ActualFramePhysicalPair851.actualPairLLPrice
#print axioms XuGap.ActualFramePhysicalPair851.actualPairLRPrice
#print axioms XuGap.ActualFramePhysicalPair851.actualPairRRPrice
