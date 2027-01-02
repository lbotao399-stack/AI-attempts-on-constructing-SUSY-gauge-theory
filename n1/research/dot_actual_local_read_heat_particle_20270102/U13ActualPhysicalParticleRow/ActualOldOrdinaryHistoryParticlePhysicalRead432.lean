import ActualOldOrdinaryHistoryParticleAliasRowRead432
import ActualOldOrdinaryHistoryParticlePhysicalAliasRead432
/-! Actual reconstructed original particle physical row on real
punctured momentum, same Ep_phys U=Ep_alias and exact inverse
phase Ui. Unlike hole, phase inverse is retained here; root
coefficient reflection reindexes it later, not complex star. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryHistoryParticlePhysicalRead432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hodd:∀a∈s::tail,a.L%2=1)
    (x:Fin 4→ℝ)(hx:∀i,|x i|≤Real.pi)(h0:x≠0)
    (r:HistAlias s.L)(j:Fin 4)(i:Fin 2):
    let L:=s.L
    let m:=s.J-1
    let p:=actualHistoryRealEmbed432 x
    let C:Matrix (Fin 4) (Fin 4) ℂ:=1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
    let X:=fun l:HistAlias L=>actualOldOrdinaryPaperGraphX432 (fun k=>
      actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum L p l))
    let E:=actualOldOrdinaryHistoryCellEpLiteral432 s tail p
    E j (r,actualOldOrdinaryPlusSpin432 i)=
      (∑l:HistAlias L,(actualAliasPhysicalPhase432 L p l r)⁻¹*
        (-actualOldOrdinaryVariableAliasT432 L m p l)*
        (∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*X l k i))/(L:ℂ)^2 ∧
    E j (r,actualOldOrdinaryMinusSpin432 i)=
      (∑l:HistAlias L,(actualAliasPhysicalPhase432 L p l r)⁻¹*
        actualOldOrdinaryVariableAliasT432 L m p l*C j (actualOldOrdinaryMinusSpin432 i))/(L:ℂ)^2:=by
  let L:=s.L
  let m:=s.J-1
  let p:=actualHistoryRealEmbed432 x
  let C:=1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  let X:=fun l:HistAlias L=>actualOldOrdinaryPaperGraphX432 (fun k=>
      actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum L p l))
  let t:=actualOldOrdinaryVariableAliasT432 L m p
  let E:=actualOldOrdinaryHistoryCellEpLiteral432 s tail p
  let Ea:=actualOldOrdinaryHistoryEpAlias432 s tail p
  have hLodd:=hodd s (List.mem_cons_self ..)
  have hG:=actualOldOrdinaryHistoryGramPunctured432 s tail hodd x hx h0
  have hread(k:Fin 4):E j (r,k)=
      (∑l:HistAlias L,(actualAliasPhysicalPhase432 L p l r)⁻¹*Ea j (l,k))/(L:ℂ)^2:=
    actualOldOrdinaryHistoryParticlePhysicalAliasRead432 s tail hLodd p hG r j k
  have hA(l:HistAlias L):Ea j (l,actualOldOrdinaryPlusSpin432 i)=
      -t l*(∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*X l k i) ∧
      Ea j (l,actualOldOrdinaryMinusSpin432 i)=t l*C j (actualOldOrdinaryMinusSpin432 i):=
    actualOldOrdinaryHistoryParticleAliasRowRead432 s tail hodd x hx h0 l j i
  change E j (r,actualOldOrdinaryPlusSpin432 i)=
    (∑l:HistAlias L,(actualAliasPhysicalPhase432 L p l r)⁻¹*(-t l)*(∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*X l k i))/(L:ℂ)^2 ∧
    E j (r,actualOldOrdinaryMinusSpin432 i)=
      (∑l:HistAlias L,(actualAliasPhysicalPhase432 L p l r)⁻¹*t l*C j (actualOldOrdinaryMinusSpin432 i))/(L:ℂ)^2
  constructor
  · rw [hread]
    congr 1
    apply Finset.sum_congr rfl;intro l _
    rw [(hA l).1]
    ring
  · rw [hread]
    congr 1
    apply Finset.sum_congr rfl;intro l _
    rw [(hA l).2]
    ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistoryParticlePhysicalRead432
