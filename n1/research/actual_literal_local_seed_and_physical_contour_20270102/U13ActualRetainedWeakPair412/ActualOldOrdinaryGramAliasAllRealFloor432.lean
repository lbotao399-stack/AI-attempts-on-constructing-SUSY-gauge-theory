import ActualOldOrdinaryHistoryGramQuantitativeReal432
import ActualOldOrdinaryGramAliasRealHermitian432
import ActualOldOrdinaryGramAliasStripUpper432
import ActualOldOrdinaryGramOriginClosure432
/-! Same literal alias Gram on entire real centered cube, including
the single regular origin by continuity, uniform before L. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000
theorem actualOldOrdinaryGramAliasAllRealFloor432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hAd:ActualOldOrdinarySpinAdmitted432 (s::tail))
    (hm:1≤s.J-1)(hodd:∀a∈s::tail,a.L%2=1)
    (w:ℝ)(hw:0<w)(hA:∀i j,DifferentiableOn ℂ
      (fun p=>actualOldOrdinaryHistoryGramAlias432 s tail p i j) (actualHistoryComplexBox432 w))
    (x:Fin 4→ℝ)(hx:∀i,|x i|≤Real.pi):
    let C:=actualOldOrdinaryHistoryGramQuantitativeConstant432 s.J
    let lo:ℝ:=((C*(s.L:ℝ))⁻¹)^2
    let A:=actualOldOrdinaryHistoryGramAlias432 s tail (actualHistoryRealEmbed432 x)
    0<C ∧ 0<lo ∧ Aᴴ=A ∧
      ∀v:ActualOldOrdinaryCompression432 s.L→ℂ,lo*actualOldOrdinaryGramL2Vec432 v^2≤
        (dotProduct (star v) (A*ᵥ v)).re:=by
  let C:=actualOldOrdinaryHistoryGramQuantitativeConstant432 s.J
  let lo:ℝ:=((C*(s.L:ℝ))⁻¹)^2
  let A:=actualOldOrdinaryHistoryGramAlias432 s tail
  have hC:0<C:=by
    unfold C actualOldOrdinaryHistoryGramQuantitativeConstant432 actualOldOrdinaryGramSolveConst432
      actualOldOrdinaryGramSolveAConst432 actualOldOrdinaryGramSolveBConst432 actualOldOrdinaryGramSolveRConst432
    have hC0:0≤actualOldOrdinaryGramPrimitiveConstant432 s.J:=by
      unfold actualOldOrdinaryGramPrimitiveConstant432 actualHistAliasLineConstant432
      have h:=actualOldOrdinaryNonprincipalGraphConstantNonneg432 s.J 0
      have hc:=actualOldNativePrincipalBoxLowerPositive432 0
      positivity
    positivity
  have hL:0<(s.L:ℝ):=by exact_mod_cast s.hL
  have hlo:0<lo:=by unfold lo;positivity
  have hfloor(y:Fin 4→ℝ)(hy0:y≠0)(hy:∀i,|y i|≤Real.pi)(v:ActualOldOrdinaryCompression432 s.L→ℂ):
      lo*actualOldOrdinaryGramL2Vec432 v^2≤(dotProduct (star v) (A (actualHistoryRealEmbed432 y)*ᵥ v)).re:=by
    have h:=(actualOldOrdinaryHistoryGramAliasQuantitativeReal432 s tail hAd hm hodd y hy hy0 v).2
    dsimp [lo,C,A]
    simpa [div_pow,div_eq_mul_inv,mul_pow,mul_comm,mul_left_comm,mul_assoc] using h
  have hHerm(y:Fin 4→ℝ)(hy0:y≠0)(hy:∀i,|y i|≤Real.pi):
      (A (actualHistoryRealEmbed432 y))ᴴ=A (actualHistoryRealEmbed432 y):=
    actualOldOrdinaryGramAliasRealHermitian432 s tail hodd y hy hy0
  refine ⟨hC,hlo,?_⟩
  by_cases h:x=0
  · subst x
    have he:actualHistoryRealEmbed432 (0:Fin 4→ℝ)=0:=by funext i;simp [actualHistoryRealEmbed432]
    rw [he]
    obtain ⟨hh,hm⟩:=actualOldOrdinaryGramOriginClosure432 A lo w hw hA hfloor hHerm
    exact ⟨hm,hh⟩
  · exact ⟨hHerm x h hx,hfloor x h hx⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramAliasAllRealFloor432
