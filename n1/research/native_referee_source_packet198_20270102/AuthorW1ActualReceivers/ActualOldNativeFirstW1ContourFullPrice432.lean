import ActualOldNativeFirstW1QuantitativeContourFourier432
import ActualOldNativeFirstW1CorrectorFullRow432
import ActualOldOrdinaryContourScaledScalarPrice432
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
noncomputable section
theorem actualOldNativeFirstW1CorrectorFullPriceFromContourFourier432(η K:ℝ)(ζ:ℕ→ℝ→ℂ)(hη:0<η)(hK:0<K)
    (hF:∀(L:ℕ)(hL:0<L),L%2=1→3≤L→
      ∀(t:ℝ)(i j:ActualOldNativeCellCompression432 L)(d:LiftVector),
       ‖actualOldNativeCellResolventFourier432 1 L (by decide) hL (ζ L t) d i j‖≤
         K*(L:ℝ)^2*Real.exp (-(η/(L:ℝ)^2)*(actualOrdinaryEllCoverLength432 d:ℝ))):

  ∃η K:ℝ,0<η ∧ 0<K ∧
    ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→
      ∀(t:ℝ)(n m:ℕ)[NeZero n][NeZero m](hn:n=L*m)
       (Read:Type)(X:Config n)(cut:NativeSite n)(readF:Link n→List Read)(a:ℝ),
        0≤a→a≤η/(2*(L:ℝ)^3)→
      ∀(x:ActualOldNativeSpinCompression432 n m)(c e:Fin 3),
      let A:=actualOldNativeCompressionCorrector432 1 L (by decide) hL hn (ζ L t) X cut readF a
      (Summable (fun d:LiftVector=>∑j:ActualOldNativeSpinCompression432 n m,‖A.coeff x j d c e‖*A.weight x j d) ∧
        (∑'d:LiftVector,∑j:ActualOldNativeSpinCompression432 n m,‖A.coeff x j d c e‖*A.weight x j d)≤K*(L:ℝ)^14) ∧
      (Summable (fun d:LiftVector=>∑i:ActualOldNativeSpinCompression432 n m,‖A.coeff i x d c e‖*A.weight i x d) ∧
        (∑'d:LiftVector,∑i:ActualOldNativeSpinCompression432 n m,‖A.coeff i x d c e‖*A.weight i x d)≤K*(L:ℝ)^14):=by
  let B:=actualOldOrdinaryContourScalarC432 η K
  have hB:0<B:=by unfold B actualOldOrdinaryContourScalarC432;positivity
  refine ⟨η,8*B,hη,by positivity,?_⟩
  intro L hL hodd h3 t n m _ _ hn Read X cut readF a ha haL x c e
  have hL1:1≤(L:ℝ):=by exact_mod_cast (show 1≤L by omega)
  let F:=actualOldOrdinaryContourScalarF432 η K L
  have hF0(d:LiftVector):0≤F d:=by unfold F actualOldOrdinaryContourScalarF432;positivity
  have hA(i j:ActualOldNativeCellCompression432 L)(d:LiftVector):‖actualOldNativeCellResolventFourier432 1 L (by decide) hL (ζ L t) d i j‖≤F d:=
    hF L hL hodd h3 t i j d
  obtain ⟨hS,hSum⟩:=actualOldOrdinaryContourScaledScalarPrice432 η K L a hη hK.le hL1 ha haL
  have hS':Summable (fun d:LiftVector=>F d*Real.exp (a*L*((∑μ:Fin 4,((d μ).natAbs:ℝ))+4))):=by
    simpa [F,actualOrdinaryEllCoverLength432,Nat.cast_sum] using hS
  have hSum':(∑'d:LiftVector,F d*Real.exp (a*L*((∑μ:Fin 4,((d μ).natAbs:ℝ))+4)))≤B*(L:ℝ)^10:=by
    simpa [F,B,actualOrdinaryEllCoverLength432,Nat.cast_sum] using hSum
  obtain ⟨⟨hRow,hR⟩,hCol,hC⟩:=actualOldNativeFirstCorrectorCompletePrice432 L hL hn (ζ L t) X cut readF a ha F hF0 hA _ hS' hSum' x c e
  have hL4:1≤(L:ℝ)^4:=one_le_pow₀ hL1
  have hcost:(4*(L:ℝ)^4+4)*(B*(L:ℝ)^10)≤8*B*(L:ℝ)^14:=by
    calc
      _≤(8*(L:ℝ)^4)*(B*(L:ℝ)^10):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _=_:=by ring
  exact ⟨⟨hRow,hR.trans hcost⟩,hCol,hC.trans hcost⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1CorrectorFullPriceFromContourFourier432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
noncomputable section
theorem actualOldNativeFirstW1ContourCorrectorFourierPrice432:
  ∃η M K:ℝ,0<η ∧ 0<M ∧ 0<K ∧
    ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→
      ∀(t:ℝ)(i j:ActualOldNativeCellCompression432 L)(d:LiftVector),
       let C:=actualOldOrdinaryHistoryGramQuantitativeConstant432 5
       let lo:=((C*(L:ℝ))⁻¹)^2
       let ζ:=actualOldOrdinaryGramContourPoint432 lo M t
       ‖actualOldNativeCellResolventFourier432 1 L (by decide) hL ζ d i j‖≤
         K*(L:ℝ)^2*Real.exp (-(η/(L:ℝ)^2)*(actualOrdinaryEllCoverLength432 d:ℝ)):=by
  obtain ⟨η,M,K,hη,hM,hK,h⟩:=actualOldOrdinaryGramPhysicalContourFourier432 5
  refine ⟨η,M,K,hη,hM,hK,?_⟩
  intro L hL hodd h3 t i j d
  let s:=actualOldNativeFirstSmoothHistory432 L hL
  have hAd:ActualOldOrdinarySpinAdmitted432 [s]:=by
    simp [ActualOldOrdinarySpinAdmitted432,s,actualOldNativeFirstSmoothHistory432,hodd,h3]
  have ho:∀a∈[s],a.L%2=1:=by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    exact hodd
  dsimp only
  rw [actualOldNativeFirstW1CorrectorFourierRebind432]
  exact h s [] rfl hAd (by simp [s,actualOldNativeFirstSmoothHistory432]) ho t i j d
theorem actualOldNativeFirstW1ContourCorrectorFullPrice432:
  ∃η M K:ℝ,0<η ∧ 0<M ∧ 0<K ∧
    ∀(L:ℕ)(hL:0<L),L%2=1→3≤L→
      ∀(t:ℝ)(n m:ℕ)[NeZero n][NeZero m](hn:n=L*m)
       (Read:Type)(X:Config n)(cut:NativeSite n)(readF:Link n→List Read)(a:ℝ),
        0≤a→a≤η/(2*(L:ℝ)^3)→
      ∀(x:ActualOldNativeSpinCompression432 n m)(c e:Fin 3),
      let C:=actualOldOrdinaryHistoryGramQuantitativeConstant432 5
      let lo:=((C*(L:ℝ))⁻¹)^2
      let ζ:=actualOldOrdinaryGramContourPoint432 lo M t
      let A:=actualOldNativeCompressionCorrector432 1 L (by decide) hL hn ζ X cut readF a
      (Summable (fun d:LiftVector=>∑j:ActualOldNativeSpinCompression432 n m,‖A.coeff x j d c e‖*A.weight x j d) ∧
        (∑'d:LiftVector,∑j:ActualOldNativeSpinCompression432 n m,‖A.coeff x j d c e‖*A.weight x j d)≤K*(L:ℝ)^14) ∧
      (Summable (fun d:LiftVector=>∑i:ActualOldNativeSpinCompression432 n m,‖A.coeff i x d c e‖*A.weight i x d) ∧
        (∑'d:LiftVector,∑i:ActualOldNativeSpinCompression432 n m,‖A.coeff i x d c e‖*A.weight i x d)≤K*(L:ℝ)^14):=by
  obtain ⟨η,M,K,hη,hM,hK,hF⟩:=actualOldNativeFirstW1ContourCorrectorFourierPrice432
  let ζ:=fun L:ℕ=>fun t:ℝ=>actualOldOrdinaryGramContourPoint432
    (((actualOldOrdinaryHistoryGramQuantitativeConstant432 5*(L:ℝ))⁻¹)^2) M t
  obtain ⟨η',K',hη',hK',h⟩:=actualOldNativeFirstW1CorrectorFullPriceFromContourFourier432 η K ζ hη hK hF
  exact ⟨η',M,K',hη',hM,hK',h⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1ContourCorrectorFourierPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstW1ContourCorrectorFullPrice432
