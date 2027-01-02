import ActualOldNativeFirstW1CorrectorFullRow432
import ActualOldOrdinaryContourScaledScalarPrice432
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
noncomputable section
theorem actualOldNativeFirstW1CorrectorFullPriceFromFourier432(η K:ℝ)(hη:0<η)(hK:0<K)
    (hF:∀(L:ℕ)(hL:0<L),L%2=1→3≤L→
      ∀(i j:ActualOldNativeCellCompression432 L)(d:LiftVector),
       ‖actualOldNativeCellResolventFourier432 1 L (by decide) hL 0 d i j‖≤
         K*(L:ℝ)^2*Real.exp (-(η/(L:ℝ)^2)*(actualOrdinaryEllCoverLength432 d:ℝ))):

  ∃η K:ℝ,0<η ∧ 0<K ∧
    ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→
      ∀(n m:ℕ)[NeZero n][NeZero m](hn:n=L*m)
       (Read:Type)(X:Config n)(cut:NativeSite n)(readF:Link n→List Read)(a:ℝ),
        0≤a→a≤η/(2*(L:ℝ)^3)→
      ∀(x:ActualOldNativeSpinCompression432 n m)(c e:Fin 3),
      let A:=actualOldNativeCompressionCorrector432 1 L (by decide) hL hn 0 X cut readF a
      (Summable (fun d:LiftVector=>∑j:ActualOldNativeSpinCompression432 n m,‖A.coeff x j d c e‖*A.weight x j d) ∧
        (∑'d:LiftVector,∑j:ActualOldNativeSpinCompression432 n m,‖A.coeff x j d c e‖*A.weight x j d)≤K*(L:ℝ)^14) ∧
      (Summable (fun d:LiftVector=>∑i:ActualOldNativeSpinCompression432 n m,‖A.coeff i x d c e‖*A.weight i x d) ∧
        (∑'d:LiftVector,∑i:ActualOldNativeSpinCompression432 n m,‖A.coeff i x d c e‖*A.weight i x d)≤K*(L:ℝ)^14):=by
  let B:=actualOldOrdinaryContourScalarC432 η K
  have hB:0<B:=by unfold B actualOldOrdinaryContourScalarC432;positivity
  refine ⟨η,8*B,hη,by positivity,?_⟩
  intro L hL hodd h3 n m _ _ hn Read X cut readF a ha haL x c e
  have hL1:1≤(L:ℝ):=by exact_mod_cast (show 1≤L by omega)
  let F:=actualOldOrdinaryContourScalarF432 η K L
  have hF0(d:LiftVector):0≤F d:=by unfold F actualOldOrdinaryContourScalarF432;positivity
  have hA(i j:ActualOldNativeCellCompression432 L)(d:LiftVector):‖actualOldNativeCellResolventFourier432 1 L (by decide) hL 0 d i j‖≤F d:=
    hF L hL hodd h3 i j d
  obtain ⟨hS,hSum⟩:=actualOldOrdinaryContourScaledScalarPrice432 η K L a hη hK.le hL1 ha haL
  have hS':Summable (fun d:LiftVector=>F d*Real.exp (a*L*((∑μ:Fin 4,((d μ).natAbs:ℝ))+4))):=by
    simpa [F,actualOrdinaryEllCoverLength432,Nat.cast_sum] using hS
  have hSum':(∑'d:LiftVector,F d*Real.exp (a*L*((∑μ:Fin 4,((d μ).natAbs:ℝ))+4)))≤B*(L:ℝ)^10:=by
    simpa [F,B,actualOrdinaryEllCoverLength432,Nat.cast_sum] using hSum
  obtain ⟨⟨hRow,hR⟩,hCol,hC⟩:=actualOldNativeFirstCorrectorCompletePrice432 L hL hn 0 X cut readF a ha F hF0 hA _ hS' hSum' x c e
  have hL4:1≤(L:ℝ)^4:=one_le_pow₀ hL1
  have hcost:(4*(L:ℝ)^4+4)*(B*(L:ℝ)^10)≤8*B*(L:ℝ)^14:=by
    calc
      _≤(8*(L:ℝ)^4)*(B*(L:ℝ)^10):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _=_:=by ring
  exact ⟨⟨hRow,hR.trans hcost⟩,hCol,hC.trans hcost⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1CorrectorFullPriceFromFourier432
