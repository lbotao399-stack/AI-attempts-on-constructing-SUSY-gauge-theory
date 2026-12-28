import XuGap.ActualNativeBandSignHaar
namespace XuGap.ActualNativeBandSignConvolution
noncomputable section
open scoped BigOperators InnerProductSpace
open XuGap.MagneticSpin947 XuGap.ActualNativeBandInvolution
open XuGap.ActualNativeBandSignHaar XuGap.ActualNativeBandCoefficient XuGap.ActualNativeBandKernel
open XuGap.ActualNativeBandOperatorMoments XuGap.ActualNativeBandHaar
open UnitAddTorus
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeGlobalBand XuGap.ActualNativeGlobalOperator

def QOp (k:ℕ) (n:HIndex):Spin→L[ℂ]Spin:=
  gamma5*((2:ℂ) • KOp k n-(if n=0 then 1 else 0))

theorem QOp_entry (k:ℕ) (n:HIndex) (i j:Fin 4):
    entryCLM i j (QOp k n)=mFourierCoeff (signHaar k i j) n:=by
  rw [Q_entry_coeff,entryCLM_apply]
  unfold QOp
  rw [ContinuousLinearMap.mul_apply,gamma5_entry]
  congr 1
  have hb:(basisSpin j) i=(if i=j then 1 else 0):=by
    simp [basisSpin,EuclideanSpace.single_apply,eq_comm]
  by_cases hn:n=0 <;> simp only [hn,if_true,if_false,true_and,false_and,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
      ContinuousLinearMap.zero_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,PiLp.zero_apply,
      KOp_basis_entry,hb]

theorem QOp_norm_le (k:ℕ) (n:HIndex):‖QOp k n‖≤2*‖KOp k n‖+(if n=0 then 1 else 0):=by
  unfold QOp
  calc
    _≤‖gamma5‖*‖(2:ℂ) • KOp k n-(if n=0 then 1 else 0)‖:=norm_mul_le _ _
    _≤1*‖(2:ℂ) • KOp k n-(if n=0 then 1 else 0)‖:=
      mul_le_mul_of_nonneg_right gamma5_norm_le (norm_nonneg _)
    _=‖(2:ℂ) • KOp k n-(if n=0 then 1 else 0)‖:=one_mul _
    _≤‖(2:ℂ) • KOp k n‖+‖(if n=0 then (1:Spin→L[ℂ]Spin) else 0)‖:=norm_sub_le _ _
    _≤_:=by
      refine add_le_add ?_ ?_
      · have h:=norm_smul_le (2:ℂ) (KOp k n)
        norm_num at h
        exact h
      · by_cases hn:n=0 <;> simp [hn]

theorem QOp_summable (k:ℕ):Summable (fun n:HIndex=>‖QOp k n‖):=by
  have hd:Summable (fun n:HIndex=>if n=0 then (1:ℝ) else 0):=by
    apply summable_of_ne_finset_zero (s:={0})
    intro n hn
    simp_all
  exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (QOp_norm_le k)
    (((KOp_summable k).mul_left 2).add hd)


theorem QOp_weighted_summable (k m:ℕ):
    Summable (fun n:HIndex=>(1+indexLength n)^m*Real.exp ((globalWidth/4)*indexLength n)*‖QOp k n‖):=by
  let w(n:HIndex):ℝ:=(1+indexLength n)^m*Real.exp ((globalWidth/4)*indexLength n)
  have hw(n:HIndex):0≤w n:=by
    have h:0 ≤ indexLength n:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
    unfold w
    positivity
  have hzero:w 0=1:=by simp [w,indexLength]
  have hd:Summable (fun n:HIndex=>if n=0 then (1:ℝ) else 0):=by
    apply summable_of_ne_finset_zero (s:={0})
    intro n hn
    simp_all
  have hs:Summable (fun n:HIndex=>2*(w n*‖KOp k n‖)+(if n=0 then 1 else 0)):=
    ((KOp_weighted_summable k m).mul_left 2).add hd
  apply Summable.of_nonneg_of_le (fun n=>mul_nonneg (hw n) (norm_nonneg _)) (fun n=>?_) hs
  have h:=mul_le_mul_of_nonneg_left (QOp_norm_le k n) (hw n)
  by_cases hn:n=0
  · subst n
    simpa [hzero] using h
  · simpa [hn,mul_left_comm] using h

theorem QOp_product_entry (k:ℕ) (a b:HIndex) (i j:Fin 4):
    entryCLM i j (QOp k a*QOp k b)=∑ l:Fin 4,
      mFourierCoeff (signHaar k i l) a*mFourierCoeff (signHaar k l j) b:=by
  simp_rw [←QOp_entry,entryCLM_apply]
  change (QOp k a (QOp k b (basisSpin j))) i=_
  have basis_expansion(v:Spin):v=∑ l:Fin 4,(v l) • basisSpin l:=by
    apply PiLp.ext
    intro a
    change v a=(EuclideanSpace.proj a) (∑ l:Fin 4,(v l) • basisSpin l)
    rw [map_sum]
    simp [basisSpin,map_smul,EuclideanSpace.single_apply,Finset.sum_ite_eq,eq_comm]
  nth_rw 1 [basis_expansion (QOp k b (basisSpin j))]
  rw [map_sum]
  change (EuclideanSpace.proj i) (∑ l:Fin 4,QOp k a ((QOp k b (basisSpin j) l) • basisSpin l))=_
  simp only [map_sum,map_smul]
  change (∑ l:Fin 4,QOp k b (basisSpin j) l*QOp k a (basisSpin l) i)=_
  apply Finset.sum_congr rfl
  intro l hl
  exact mul_comm _ _

theorem QOp_convolution (k:ℕ) (n:HIndex):
    (∑' r:HIndex,QOp k r*QOp k (n-r))=if n=0 then 1 else 0:=by
  let C:=∑' r:HIndex,‖QOp k r‖
  have hC(r:HIndex):‖QOp k r‖≤C:=
    (QOp_summable k).le_tsum r (fun _ _=>norm_nonneg _)
  have hs:Summable (fun r:HIndex=>QOp k r*QOp k (n-r)):=by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun r=>?_) ((QOp_summable k).mul_right C)
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hC (n-r)) (norm_nonneg _))
  apply operator_ext
  intro i j
  have h:HasSum (fun r:HIndex=>entryCLM i j (QOp k r*QOp k (n-r)))
      (entryCLM i j (∑' r:HIndex,QOp k r*QOp k (n-r))):=(entryCLM i j).hasSum hs.hasSum
  simp_rw [QOp_product_entry] at h
  have he:=h.unique (Q_entry_convolution k i j n)
  rw [he,entryCLM_apply]
  by_cases hn:n=0 <;> simp [hn,basisSpin,EuclideanSpace.single_apply,eq_comm]

end
end XuGap.ActualNativeBandSignConvolution
#print axioms XuGap.ActualNativeBandSignConvolution.QOp_entry
#print axioms XuGap.ActualNativeBandSignConvolution.QOp_norm_le
#print axioms XuGap.ActualNativeBandSignConvolution.QOp_summable
#print axioms XuGap.ActualNativeBandSignConvolution.QOp_weighted_summable
#print axioms XuGap.ActualNativeBandSignConvolution.QOp_product_entry
#print axioms XuGap.ActualNativeBandSignConvolution.QOp_convolution
