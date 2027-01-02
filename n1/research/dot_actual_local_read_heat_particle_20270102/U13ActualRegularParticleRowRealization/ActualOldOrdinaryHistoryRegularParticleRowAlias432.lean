import ActualOldOrdinaryRegularPrincipalParticleRow432
import ActualOldOrdinaryHistoryAllRealPunctures432
import ActualOldOrdinaryOrdinaryGramPunctured432
/-! Literal original regular particle ROW alias bank. Actual
minus read t_l C row−. Plus nonprincipal is -t_l C_rowminus X_l;
principal regular term is negative actual t0^-1 bracket.
Real punctured identity uses actual D/H and t0 guards, no
complex conjugation of regular analytic function. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1200000

def actualOldOrdinaryHistoryRegularParticleRowAlias432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(j:Fin 4)(p:HistMomentum)(l:HistAlias s.L)(k:Fin 4):ℂ:=
  let C:Matrix (Fin 4) (Fin 4) ℂ:=1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p
  if h:k.val<2 then
    let i:Fin 2:=⟨k.val,h⟩
    if l=histPrincipalAlias s.L s.hL then -actualOldOrdinaryWeightedPrincipalProjectedParticleRow432 s tail p j i
    else
      let X:=actualOldOrdinaryPaperGraphX432 (fun q=>
        actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 q) (histAliasMomentum s.L p l))
      (-(t l))*(∑a:Fin 2,C j (actualOldOrdinaryMinusSpin432 a)*X a i)
  else t l*C j k

theorem actualOldOrdinaryHistoryRegularParticleRowAliasRealizes432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hodd:∀a∈s::tail,a.L%2=1)
    (j:Fin 4)(x:Fin 4→ℝ)(hx:∀i,|x i|≤Real.pi)(h0:x≠0):
    let p:=actualHistoryRealEmbed432 x
    let C:Matrix (Fin 4) (Fin 4) ℂ:=1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
    let X:=fun l:HistAlias s.L=>actualOldOrdinaryPaperGraphX432 (fun k=>
      actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum s.L p l))
    let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p
    ∀(l:HistAlias s.L)(i:Fin 2),
      actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j p l (actualOldOrdinaryPlusSpin432 i)=
        -t l*(∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*X l k i) ∧
      actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j p l (actualOldOrdinaryMinusSpin432 i)=
        t l*C j (actualOldOrdinaryMinusSpin432 i):=by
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
  · unfold actualOldOrdinaryHistoryRegularParticleRowAlias432
    have hi:(actualOldOrdinaryPlusSpin432 i).val<2:=i.isLt
    rw [dif_pos hi]
    have hi':(⟨(actualOldOrdinaryPlusSpin432 i).val,hi⟩:Fin 2)=i:=rfl
    rw [hi']
    by_cases hl:l=a
    · subst l;rw [if_pos rfl]
      rw [←actualOldOrdinaryWeightedPrincipalProjectedParticleRowRealizes432 s tail hL hM p hD hH j i ha]
      ring
    · rw [if_neg hl]
  · unfold actualOldOrdinaryHistoryRegularParticleRowAlias432
    have hi:¬(actualOldOrdinaryMinusSpin432 i).val<2:=by
      change ¬ i.val+2<2
      omega
    rw [dif_neg hi]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistoryRegularParticleRowAliasRealizes432
