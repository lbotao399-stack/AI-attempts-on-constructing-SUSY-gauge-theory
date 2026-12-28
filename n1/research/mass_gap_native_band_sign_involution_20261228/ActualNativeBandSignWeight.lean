import XuGap.ActualNativeBandSignConvolution
namespace XuGap.ActualNativeBandSignConvolution
noncomputable section
open scoped BigOperators
open XuGap.MagneticSpin947 XuGap.ActualNativeBandSignHaar XuGap.ActualNativeBandKernel
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeGlobalBand XuGap.ActualNativeGlobalOperator
theorem QOp_weighted_uniform (k m:ℕ):
    (∑' n:HIndex,(1+indexLength n)^m*Real.exp ((globalWidth/4)*indexLength n)*‖QOp k n‖)≤
      32*globalBound*(∑' z:ActualMagneticStripMoments.Displacement,
        (1+ActualMagneticStripMoments.length z)^m*Real.exp (-(globalWidth/2-globalWidth/4)*ActualMagneticStripMoments.length z))+1:=by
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
  have hK:Summable (fun n:HIndex=>w n*‖KOp k n‖):=KOp_weighted_summable k m
  have hs:Summable (fun n:HIndex=>2*(w n*‖KOp k n‖)+(if n=0 then 1 else 0)):=
    (hK.mul_left 2).add hd
  change (∑' n:HIndex,w n*‖QOp k n‖)≤_
  calc
    _≤(∑' n:HIndex,(2*(w n*‖KOp k n‖)+(if n=0 then 1 else 0))):=
      (QOp_weighted_summable k m).tsum_le_tsum (fun n=>by
        change w n*‖QOp k n‖≤2*(w n*‖KOp k n‖)+(if n=0 then 1 else 0)
        have h:=mul_le_mul_of_nonneg_left (QOp_norm_le k n) (hw n)
        by_cases hn:n=0
        · subst n
          simpa [hzero] using h
        · simpa [hn,mul_left_comm] using h) hs
    _=2*(∑' n:HIndex,w n*‖KOp k n‖)+1:=by
      rw [Summable.tsum_add (hK.mul_left 2) hd,tsum_mul_left,tsum_ite_eq]
    _≤_:=by
      calc
        _≤2*(16*globalBound*(∑' z:ActualMagneticStripMoments.Displacement,
            (1+ActualMagneticStripMoments.length z)^m*Real.exp (-(globalWidth/2-globalWidth/4)*ActualMagneticStripMoments.length z)))+1:=
          add_le_add_right (mul_le_mul_of_nonneg_left (KOp_weighted_uniform k m) (by norm_num)) 1
        _=_:=by ring


end
end XuGap.ActualNativeBandSignConvolution
#print axioms XuGap.ActualNativeBandSignConvolution.QOp_weighted_uniform
