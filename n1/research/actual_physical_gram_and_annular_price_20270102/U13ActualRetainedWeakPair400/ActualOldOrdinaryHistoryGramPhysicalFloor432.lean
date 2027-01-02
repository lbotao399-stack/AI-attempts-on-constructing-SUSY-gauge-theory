import ActualOldOrdinaryHistoryGramQuantitativeReal432
import ActualOldOrdinaryGramPhysicalUnitary432
import ActualOldOrdinaryHistoryGramAlias432
/-! Actual reconstructed literal physical Gram, not an independently
fitted matrix: quantitative lower from its exact real DFT. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators ComplexConjugate
set_option maxHeartbeats 2000000
theorem actualOldOrdinaryHistoryGramPhysicalFloor432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hAd:ActualOldOrdinarySpinAdmitted432 (s::tail))
    (hm:1≤s.J-1)(hodd:∀a∈s::tail,a.L%2=1)
    (x:Fin 4→ℝ)(hx:∀i,|x i|≤Real.pi)(h0:x≠0)
    (v:ActualOldOrdinaryCompression432 s.L→ℂ):
    let C:=actualOldOrdinaryHistoryGramQuantitativeConstant432 s.J
    let p:=actualHistoryRealEmbed432 x
    0<C ∧
      (actualOldOrdinaryGramL2Vec432 v/(C*(s.L:ℝ)))^2≤
        (dotProduct (star v) (actualOldOrdinaryHistoryCellGramLiteral432 s tail p*ᵥ v)).re:=by
  let p:=actualHistoryRealEmbed432 x
  let V:=actualOldOrdinaryCompressionDFT432 s.L p
  let Vi:=actualOldOrdinaryCompressionIDFT432 s.L p
  let G:=actualOldOrdinaryHistoryCellGramLiteral432 s tail p
  let A:=actualOldOrdinaryHistoryGramAlias432 s tail p
  let z:=Vi*ᵥ v
  have hp:∀i,conj (p i)=p i:=by intro i;simp [p,actualHistoryRealEmbed432]
  have hV:Vᴴ=Vi:=actualOldOrdinaryGramCompressionDFTStar432 s.L p hp
  have hI:Vi*V=1 ∧ V*Vi=1:=actualOldOrdinaryCompressionDFTInverse432 s.L s.hL p
  have hz:V*ᵥ z=v:=by dsimp [z];rw [Matrix.mulVec_mulVec,hI.2,Matrix.one_mulVec]
  have hG:G*V=V*A:=actualOldOrdinaryHistoryGramAliasIntertwine432 s tail (hodd s (List.mem_cons_self ..)) p
  have hmul:G*ᵥ v=V*ᵥ (A*ᵥ z):=by rw [←hz,Matrix.mulVec_mulVec,hG,←Matrix.mulVec_mulVec]
  have hd:dotProduct (star v) (G*ᵥ v)=dotProduct (star z) (A*ᵥ z):=by
    rw [hmul,actualOldOrdinaryGramL2DotAdjoint432,hV]
  have hn:actualOldOrdinaryGramL2Vec432 z=actualOldOrdinaryGramL2Vec432 v:=
    (actualOldOrdinaryGramCompressionL2432 s.L s.hL p hp v).2
  obtain ⟨hC,hA⟩:=actualOldOrdinaryHistoryGramAliasQuantitativeReal432 s tail hAd hm hodd x hx h0 z
  change 0<actualOldOrdinaryHistoryGramQuantitativeConstant432 s.J ∧
    (actualOldOrdinaryGramL2Vec432 v/(actualOldOrdinaryHistoryGramQuantitativeConstant432 s.J*(s.L:ℝ)))^2≤
      (dotProduct (star v) (G*ᵥ v)).re
  rw [hd,←hn]
  exact ⟨hC,hA⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistoryGramPhysicalFloor432
