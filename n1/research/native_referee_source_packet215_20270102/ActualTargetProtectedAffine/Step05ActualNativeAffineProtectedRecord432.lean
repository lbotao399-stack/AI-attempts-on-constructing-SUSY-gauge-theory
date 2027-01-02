import Step05ActualNativeAffinePhysicalFrameZero432
import Step05ActualNativeAffinePeriodizedPathEnd432
import ActualProtectedRecordRootedLinearCore432

/-! Actual original protected record: same ordered draw roster, both
physical endpoint frames in ONE lifted affine chart, same actual straight
connector. Relative right-frame correction is retained until averaging. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeAdditiveAxialCurl851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualAffineProtectedRecordLinear432(hL:0<L)(hodd:L%2=1)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(a:Cochain N.val)
    (b:Fin 4→Fin 4→ℝ)(hdiag:∀j,b j j=0)(hskew:∀i j,b i j= -b j i)
    (c:ℝ)(t:LiftVector)
    (hMean:∀j,∑u:I,(D.lift u j:ℝ)=0)
    (hRoot:D.rootL=rawTopNativePeriodizeLiftSite432 (n:=N.val) t)
    (hReadL:∀x u o,∀d∈rawTopNativeLiftedPathDescriptors432 (t+D.lift x) (actualOrderedLiftRoute o (D.lift u-D.lift x)),
      a (rawTopNativePeriodizeLiftDescriptor432 (n:=N.val) d).1=firstLiftedAffine432 b c d.1.1 d.1.2)
    (hReadR:∀x u o,∀d∈rawTopNativeLiftedPathDescriptors432
      ((t+(fun j=>if D.axis=j then (L:ℤ) else 0))+D.lift x) (actualOrderedLiftRoute o (D.lift u-D.lift x)),
      a (rawTopNativePeriodizeLiftDescriptor432 (n:=N.val) d).1=firstLiftedAffine432 b c d.1.1 d.1.2)
    (hReadS:∀q:ActualFirstVariableOffsetChoice L J,∀d∈rawTopNativeLiftedPathDescriptors432
      (t+D.lift (D.member q)) (List.replicate L (.inl D.axis)),
      a (rawTopNativePeriodizeLiftDescriptor432 (n:=N.val) d).1=firstLiftedAffine432 b c d.1.1 d.1.2):
    actualFirstRecordRootedBondLinear432 D a=(L:ℝ)*firstLiftedAffine432 b c t D.axis:=by
  let tR:LiftVector:=t+(fun j=>if D.axis=j then (L:ℤ) else 0)
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  have hAxis:axisRoute D.axis (L:ℤ)=List.replicate L (.inl D.axis):=by simp [axisRoute]
  have hRootR:D.rootR=rawTopNativePeriodizeLiftSite432 (n:=N.val) tR:=by
    rw [←D.rootSpacing,hRoot,←hAxis,actualAffinePeriodizedEndSigned432]
    congr 1
    funext j
    simp [tR,axisRoute_net,Pi.add_apply]
  have hSiteL(x:I):WL.site x=rawTopNativePeriodizeLiftSite432 (n:=N.val) (t+D.lift x):=by
    simp only [WL,actualOrderedFrameTable,hRoot,actualAffinePeriodizedCanonicalEnd432]
  have hSiteR(x:I):WR.site x=rawTopNativePeriodizeLiftSite432 (n:=N.val) (tR+D.lift x):=by
    simp only [WR,actualOrderedFrameTable,hRootR,actualAffinePeriodizedCanonicalEnd432]
  have hFL(x:I):frameResponse WL.site WL.pair WL.weight a x=
      ∑j:Fin 4,(D.lift x j:ℝ)*firstLiftedAffine432 b c t j:=
    actualAffinePhysicalTranslatedFrameResponse432 a b hdiag hskew c D.rootL D.lift D.σL t hMean hSiteL hReadL x
  have hFR(x:I):frameResponse WR.site WR.pair WR.weight a x=
      ∑j:Fin 4,(D.lift x j:ℝ)*firstLiftedAffine432 b c tR j:=
    actualAffinePhysicalTranslatedFrameResponse432 a b hdiag hskew c D.rootR D.lift D.σR tR hMean hSiteR hReadR x
  have hS(q:ActualFirstVariableOffsetChoice L J):
      sumSigned a (WL.site (D.member q)) (List.replicate L (.inl D.axis))=
      (L:ℝ)*firstLiftedAffine432 b c (t+D.lift (D.member q)) D.axis:=by
    rw [hSiteL,actualLiftedAffinePhysicalWord432 a b c _ _ (hReadS q),←hAxis,
      actualLiftedAffineAxisRoute432 b hdiag]
    norm_cast
  have hDraw(j:Fin 4):(∑q:ActualFirstVariableOffsetChoice L J,(D.lift (D.member q) j:ℝ))=0:=by
    simp_rw [D.memberLift]
    exact_mod_cast actualFirstDrawOffsetSumZero432 L J hodd j
  change (∑q:ActualFirstVariableOffsetChoice L J,(1/(L:ℝ)^(4*J))*
    ((frameResponse WL.site WL.pair WL.weight a (D.member q)-frameResponse WL.site WL.pair WL.weight a D.r0)+
       sumSigned a (WL.site (D.member q)) (List.replicate L (.inl D.axis))-
       (frameResponse WR.site WR.pair WR.weight a (D.member q)-frameResponse WR.site WR.pair WR.weight a D.r0)))=_
  let W:ℝ:=1/(L:ℝ)^(4*J)
  let F:=fun (v:LiftVector) (q:ActualFirstVariableOffsetChoice L J)=>
    ∑j:Fin 4,(D.lift (D.member q) j:ℝ)*firstLiftedAffine432 b c v j
  let S:=fun q:ActualFirstVariableOffsetChoice L J=>firstLiftedAffine432 b c (D.lift (D.member q)) D.axis
  let C:ℝ:=(L:ℝ)*firstLiftedAffine432 b c t D.axis
  have he(q:ActualFirstVariableOffsetChoice L J):
    (frameResponse WL.site WL.pair WL.weight a (D.member q)-frameResponse WL.site WL.pair WL.weight a D.r0)+
       sumSigned a (WL.site (D.member q)) (List.replicate L (.inl D.axis))-
       (frameResponse WR.site WR.pair WR.weight a (D.member q)-frameResponse WR.site WR.pair WR.weight a D.r0)=
       C+(L:ℝ)*S q+F t q-F tR q:=by
    rw [hFL,hFL,hFR,hFR,hS,D.rootLift]
    simp only [Pi.zero_apply,Int.cast_zero,zero_mul,Finset.sum_const_zero,sub_zero,
      actualAffineTranslate432,C,S,F]
    ring
  simp_rw [he]
  change (∑q:ActualFirstVariableOffsetChoice L J,W*(C+(L:ℝ)*S q+F t q-F tR q))=C
  have hF(v:LiftVector):(∑q:ActualFirstVariableOffsetChoice L J,F v q)=0:=by
    unfold F
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul,hDraw,zero_mul]
    simp
  have hS0:(∑q:ActualFirstVariableOffsetChoice L J,S q)=0:=by
    unfold S firstLiftedAffine432
    rw [←Finset.mul_sum,Finset.sum_comm]
    simp_rw [←Finset.sum_mul,hDraw,zero_mul]
    simp
  have hWF(v:LiftVector):(∑q:ActualFirstVariableOffsetChoice L J,W*F v q)=0:=by
    rw [←Finset.mul_sum,hF,mul_zero]
  have hWS:(∑q:ActualFirstVariableOffsetChoice L J,W*((L:ℝ)*S q))=0:=by
    rw [←Finset.mul_sum,←Finset.mul_sum,hS0,mul_zero,mul_zero]
  simp_rw [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [hWF t,hWF tR,hWS,add_zero,add_zero,sub_zero,←Finset.sum_mul]
  exact congrArg (fun z:ℝ=>z*C) (actualFirstRecordOffsetWeight432 (J:=J) hL) |>.trans (one_mul C)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualAffineProtectedRecordLinear432
