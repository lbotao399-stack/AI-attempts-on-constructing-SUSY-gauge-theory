import ActualOldOrdinaryRegularPrincipalProjectedX432
import ActualOldOrdinaryHistoryAllRealPunctures432
import ActualOldOrdinaryOrdinaryGramPunctured432
/-! Actual regularized weighted hole alias source on whole complex
box. True plus read t_l H+, nonprincipal minus true t_l X_l H+;
principal minus exact same Eq6 t_c^-1 cancellation, no pole.
Literal real punctured weighted graph identity populated with
actual t_c nonzero (p224), actual D/H guards (p304). -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1200000

def actualOldOrdinaryHistoryRegularHoleAlias432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(j:Fin 4)(p:HistMomentum)(l:HistAlias s.L)(k:Fin 4):ℂ:=
  let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p
  if h:k.val<2 then t l*H k j
  else
    let i:Fin 2:=⟨k.val-2,by have hk:=k.isLt;omega⟩
    if l=histPrincipalAlias s.L s.hL then actualOldOrdinaryWeightedPrincipalProjectedX432 s tail p j i
    else
      let X:=actualOldOrdinaryPaperGraphX432 (fun q=>
        actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 q) (histAliasMomentum s.L p l))
      t l*(X*ᵥ(fun a=>H (actualOldOrdinaryPlusSpin432 a) j)) i

theorem actualOldOrdinaryHistoryRegularHoleAliasRealizes432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hodd:∀a∈s::tail,a.L%2=1)
    (j:Fin 4)(x:Fin 4→ℝ)(hx:∀i,|x i|≤Real.pi)(h0:x≠0):
    let p:=actualHistoryRealEmbed432 x
    let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
    let X:=fun l:HistAlias s.L=>actualOldOrdinaryPaperGraphX432 (fun k=>
      actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum s.L p l))
    let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p
    ∀(l:HistAlias s.L)(i:Fin 2),
      actualOldOrdinaryHistoryRegularHoleAlias432 s tail j p l (actualOldOrdinaryPlusSpin432 i)=t l*H (actualOldOrdinaryPlusSpin432 i) j ∧
      actualOldOrdinaryHistoryRegularHoleAlias432 s tail j p l (actualOldOrdinaryMinusSpin432 i)=t l*(X l*ᵥ(fun k=>H (actualOldOrdinaryPlusSpin432 k) j)) i:=by
  let p:=actualHistoryRealEmbed432 x
  let a:=histPrincipalAlias s.L s.hL
  have hL:=hodd s (List.mem_cons_self ..)
  have hM:=actualOldOrdinarySpinWidthOddFromSteps432 tail (fun b hb=>hodd b (List.mem_cons_of_mem s hb))
  obtain ⟨hD,hH,hDl,hHl⟩:=actualOldOrdinaryHistoryAllRealPunctures432 s tail hodd x hx h0
  have hx':∀k,|(p k).re|≤3*Real.pi/2:=by
    intro k
    change |x k|≤_
    exact (hx k).trans (by linarith [Real.pi_pos])
  have hy:∀k,|(p k).im|≤0:=by intro k;simp [p,actualHistoryRealEmbed432]
  have ha:actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p a≠0:=
    (actualOldOrdinaryVariableAliasTPrincipalSquareInv432 s.L (s.J-1) s.hL p 0
      (by norm_num) (by norm_num) (by
        norm_num
        unfold actualHistPrincipalLineLowerConst432
        positivity) hx' hy).1
  dsimp only []
  intro l i
  constructor
  · unfold actualOldOrdinaryHistoryRegularHoleAlias432
    have hi:(actualOldOrdinaryPlusSpin432 i).val<2:=i.isLt
    rw [dif_pos hi]
  · unfold actualOldOrdinaryHistoryRegularHoleAlias432
    have hi:¬(actualOldOrdinaryMinusSpin432 i).val<2:=by
      change ¬ i.val+2<2
      omega
    rw [dif_neg hi]
    have hs:(⟨(actualOldOrdinaryMinusSpin432 i).val-2,by omega⟩:Fin 2)=i:=by
      apply Fin.ext
      change i.val+2-2=i.val
      omega
    rw [hs]
    by_cases hl:l=a
    · subst l
      rw [if_pos rfl]
      exact (actualOldOrdinaryWeightedPrincipalProjectedXRealizes432 s tail hL hM p hD hH j i ha).symm
    · rw [if_neg hl]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistoryRegularHoleAliasRealizes432
