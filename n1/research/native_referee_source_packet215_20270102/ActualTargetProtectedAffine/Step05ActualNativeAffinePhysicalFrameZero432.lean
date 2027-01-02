import Step05ActualNativeAffineOrderedFrame432
import Step05ActualNativeAffineWordPhysical432
import ActualFrameOrderedPairMixedIncidence432

/-! Literal old uniform unrooted frame response on the local affine
field. This is the order-averaged direct pair transport, not the based
log itself: preliminary terms are retained in the next receiver. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeAdditiveAxialCurl851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
variable {I:Type}[Fintype I][Nonempty I]

theorem actualAffineRadialContractZero432(b:Fin 4→Fin 4→ℝ)
    (hskew:∀i j,b i j= -b j i)(c:ℝ)(x:LiftVector):
    (∑i:Fin 4,(x i:ℝ)*firstLiftedAffine432 b c x i)=0:=by
  let T:=fun i j:Fin 4=>(x i:ℝ)*((c/2)*(x j:ℝ)*b j i)
  have hT:∀i j,T i j= -T j i:=by
    intro i j
    dsimp [T]
    rw [hskew j i]
    ring
  have he:(∑i:Fin 4,∑j:Fin 4,T i j)=-(∑i:Fin 4,∑j:Fin 4,T i j):=by
    conv_lhs=>rw [Finset.sum_comm]
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact hT j i
  have hz:(∑i:Fin 4,∑j:Fin 4,T i j)=0:=by linarith
  simpa only [firstLiftedAffine432,T,Finset.mul_sum,mul_assoc] using hz

theorem actualAffineCenteredPairMeanZero432(b:Fin 4→Fin 4→ℝ)
    (hskew:∀i j,b i j= -b j i)(c:ℝ)(lift:I→LiftVector)
    (hMean:∀j,∑u:I,(lift u j:ℝ)=0)(x:I):
    (∑u:I,∑j:Fin 4,((lift u-lift x) j:ℝ)*
      firstLiftedAffine432 b c (lift x) j)=0:=by
  rw [Finset.sum_comm]
  simp only [Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,←Finset.sum_mul,
    hMean,zero_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,zero_sub]
  simp_rw [mul_assoc]
  rw [Finset.sum_neg_distrib,←Finset.mul_sum,actualAffineRadialContractZero432 b hskew]
  ring

theorem actualAffinePhysicalFrameResponseZero432(a:Cochain n)(b:Fin 4→Fin 4→ℝ)
    (hdiag:∀j,b j j=0)(hskew:∀i j,b i j= -b j i)(c:ℝ)
    (root:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (hMean:∀j,∑u:I,(lift u j:ℝ)=0)
    (hSite:∀x,(actualOrderedFrameTable root lift σ).site x=
      rawTopNativePeriodizeLiftSite432 (n:=n) (lift x))
    (hRead:∀x u o,∀d∈rawTopNativeLiftedPathDescriptors432 (lift x) (actualOrderedLiftRoute o (lift u-lift x)),
      a (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1=firstLiftedAffine432 b c d.1.1 d.1.2)
    (x:I):
    frameResponse (actualOrderedFrameTable root lift σ).site (actualOrderedFrameTable root lift σ).pair
      (actualOrderedFrameTable root lift σ).weight a x=0:=by
  unfold frameResponse
  rw [hSite x]
  simp only [actualOrderedFrameTable]
  have hW(u:I)(o:FrameOrder):
      sumSigned a (rawTopNativePeriodizeLiftSite432 (n:=n) (lift x)) (actualOrderedLiftRoute o (lift u-lift x))=
      actualLiftedAffineWord432 b c (lift x) (actualOrderedLiftRoute o (lift u-lift x)):=
      actualLiftedAffinePhysicalWord432 a b c _ _ (hRead x u o)
  simp_rw [hW]
  have hm(u:I): (1/24:ℝ)*(∑o:FrameOrder,
      actualLiftedAffineWord432 b c (lift x) (actualOrderedLiftRoute o (lift u-lift x)))=
      ∑j:Fin 4,((lift u-lift x) j:ℝ)*firstLiftedAffine432 b c (lift x) j:=by
    have he:=actualOrderedFrameAffineMean432 b hdiag hskew c (lift x) (lift u-lift x)
    norm_num [Fintype.card_perm,FrameOrder] at he
    simpa only [div_eq_mul_inv,one_mul,mul_comm,Pi.sub_apply,Int.cast_sub] using he
  have hm'(u:I):(∑o:FrameOrder,(1/24:ℝ)*
      actualLiftedAffineWord432 b c (lift x) (actualOrderedLiftRoute o (lift u-lift x)))=
      ∑j:Fin 4,((lift u-lift x) j:ℝ)*firstLiftedAffine432 b c (lift x) j:=by
    rw [←Finset.mul_sum,hm]
  simp_rw [hm']
  rw [actualAffineCenteredPairMeanZero432 b hskew c lift hMean x]
  simp
theorem actualAffineTranslate432 (b:Fin 4→Fin 4→ℝ)(c:ℝ)(t x:LiftVector)(i:Fin 4):
    firstLiftedAffine432 b c (t+x) i=firstLiftedAffine432 b c t i+firstLiftedAffine432 b c x i:=by
  unfold firstLiftedAffine432
  simp [Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib,mul_add]

theorem actualAffineCenteredTranslatedPairMean432(b:Fin 4→Fin 4→ℝ)
    (hskew:∀i j,b i j= -b j i)(c:ℝ)(lift:I→LiftVector)(t:LiftVector)
    (hMean:∀j,∑u:I,(lift u j:ℝ)=0)(x:I):
    (∑u:I,∑j:Fin 4,((lift u-lift x) j:ℝ)*
      firstLiftedAffine432 b c (t+lift x) j)=
    -(Fintype.card I:ℝ)*(∑j:Fin 4,(lift x j:ℝ)*firstLiftedAffine432 b c t j):=by
  simp_rw [actualAffineTranslate432,mul_add,Finset.sum_add_distrib,
    actualAffineCenteredPairMeanZero432 b hskew c lift hMean x,add_zero]
  rw [Finset.sum_comm]
  simp only [Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,←Finset.sum_mul,
    hMean,zero_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,zero_sub]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actualAffinePhysicalTranslatedFrameResponse432(a:Cochain n)(b:Fin 4→Fin 4→ℝ)
    (hdiag:∀j,b j j=0)(hskew:∀i j,b i j= -b j i)(c:ℝ)
    (root:Site n)(lift:I→LiftVector)(σ:FrameOrder)(t:LiftVector)
    (hMean:∀j,∑u:I,(lift u j:ℝ)=0)
    (hSite:∀x,(actualOrderedFrameTable root lift σ).site x=
      rawTopNativePeriodizeLiftSite432 (n:=n) (t+lift x))
    (hRead:∀x u o,∀d∈rawTopNativeLiftedPathDescriptors432 (t+lift x) (actualOrderedLiftRoute o (lift u-lift x)),
      a (rawTopNativePeriodizeLiftDescriptor432 (n:=n) d).1=firstLiftedAffine432 b c d.1.1 d.1.2)
    (x:I):
    frameResponse (actualOrderedFrameTable root lift σ).site (actualOrderedFrameTable root lift σ).pair
      (actualOrderedFrameTable root lift σ).weight a x=
      ∑j:Fin 4,(lift x j:ℝ)*firstLiftedAffine432 b c t j:=by
  unfold frameResponse
  rw [hSite x]
  simp only [actualOrderedFrameTable]
  have hW(u:I)(o:FrameOrder):
      sumSigned a (rawTopNativePeriodizeLiftSite432 (n:=n) (t+lift x)) (actualOrderedLiftRoute o (lift u-lift x))=
      actualLiftedAffineWord432 b c (t+lift x) (actualOrderedLiftRoute o (lift u-lift x)):=
      actualLiftedAffinePhysicalWord432 a b c _ _ (hRead x u o)
  simp_rw [hW]
  have hm(u:I): (1/24:ℝ)*(∑o:FrameOrder,
      actualLiftedAffineWord432 b c (t+lift x) (actualOrderedLiftRoute o (lift u-lift x)))=
      ∑j:Fin 4,((lift u-lift x) j:ℝ)*firstLiftedAffine432 b c (t+lift x) j:=by
    have he:=actualOrderedFrameAffineMean432 b hdiag hskew c (t+lift x) (lift u-lift x)
    norm_num [Fintype.card_perm,FrameOrder] at he
    simpa only [div_eq_mul_inv,one_mul,mul_comm,Pi.sub_apply,Int.cast_sub] using he
  have hm'(u:I):(∑o:FrameOrder,(1/24:ℝ)*
      actualLiftedAffineWord432 b c (t+lift x) (actualOrderedLiftRoute o (lift u-lift x)))=
      ∑j:Fin 4,((lift u-lift x) j:ℝ)*firstLiftedAffine432 b c (t+lift x) j:=by
    rw [←Finset.mul_sum,hm]
  simp_rw [hm']
  rw [actualAffineCenteredTranslatedPairMean432 b hskew c lift t hMean x]
  have hc:(Fintype.card I:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  field_simp [hc] <;> ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualAffinePhysicalTranslatedFrameResponse432
#print axioms Step17Source.Occupied.Marked.actualAffinePhysicalFrameResponseZero432
