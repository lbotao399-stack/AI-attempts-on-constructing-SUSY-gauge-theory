import ActualOldOrdinaryHistoryHolePhysicalRead432
import ActualOldOrdinaryPhysicalCoefficientPuncture432
import ActualOldOrdinaryEndAliasSymbolCore432
/-! Actual continuous original physical Eh coefficient reentry
from the exact regular alias end on the punctured real cube.
The only remaining inputs are actual principal regular alias
identities (not arbitrary physical coefficients); p=0 is ignored
by the exact original Lebesgue integral. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix Complex Set MeasureTheory
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000

theorem actualOldOrdinaryHistoryHoleCoefficientAE432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hodd:∀a∈s::tail,a.L%2=1)
    (j:Fin 4)(F:HistMomentum→HistAlias s.L→Fin 4→ℂ)
    (hF:∀x:Momentum,(∀i,|x i|≤Real.pi)→x≠0→
      let L:=s.L
      let p:=actualHistoryRealEmbed432 x
      let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
      let X:=fun l:HistAlias L=>actualOldOrdinaryPaperGraphX432 (fun k=>
        actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum L p l))
      let t:=actualOldOrdinaryVariableAliasT432 L (s.J-1) p
      ∀(l:HistAlias L)(i:Fin 2),
        F p l (actualOldOrdinaryPlusSpin432 i)=t l*H (actualOldOrdinaryPlusSpin432 i) j ∧
        F p l (actualOldOrdinaryMinusSpin432 i)=t l*(X l*ᵥ(fun k=>H (actualOldOrdinaryPlusSpin432 k) j)) i)
    (r:ActualOldOrdinaryFineCell432 s.L)(d:LiftVector):
    actualPhysicalScalarComplexCoeff432
      (fun x:Momentum=>actualOldOrdinaryHistoryCellEhLiteral432 s tail (actualHistoryRealEmbed432 x) r j) d=
      actualOldOrdinaryEndAliasPhysical432 s.L F r d:=by
  unfold actualOldOrdinaryEndAliasPhysical432
  apply actualOldOrdinaryPhysicalCoefficientPuncture432
  intro x hx h0
  have hx':∀i,|x i|≤Real.pi:=by
    intro i
    have hxi:(x i)∈Icc (-Real.pi) Real.pi:=hx i
    exact abs_le.mpr hxi
  let p:=actualHistoryRealEmbed432 x
  have hread(i:Fin 2):=actualOldOrdinaryHistoryHolePhysicalRead432 s tail hodd x hx' h0 r.1 j i
  let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  let X:=fun l:HistAlias s.L=>actualOldOrdinaryPaperGraphX432 (fun k=>
      actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum s.L p l))
  let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p
  have hF':∀(l:HistAlias s.L)(i:Fin 2),
      F p l (actualOldOrdinaryPlusSpin432 i)=t l*H (actualOldOrdinaryPlusSpin432 i) j ∧
      F p l (actualOldOrdinaryMinusSpin432 i)=t l*(X l*ᵥ(fun k=>H (actualOldOrdinaryPlusSpin432 k) j)) i:=
    hF x hx' h0
  change actualOldOrdinaryHistoryCellEhLiteral432 s tail p r j=
    actualOldOrdinaryEndAliasSymbol432 s.L F r p
  unfold actualOldOrdinaryEndAliasSymbol432 actualOldOrdinaryAliasInverse432
  by_cases hi:r.2.val<2
  · let i:Fin 2:=⟨r.2.val,hi⟩
    have he:r.2=actualOldOrdinaryPlusSpin432 i:=by apply Fin.ext;rfl
    rcases r with ⟨rr,sp⟩
    change sp=actualOldOrdinaryPlusSpin432 i at he
    rw [he]
    rw [(hread i).1]
    congr 1
    apply Finset.sum_congr rfl;intro l _
    change actualAliasPhysicalPhase432 s.L p l rr*t l*H (actualOldOrdinaryPlusSpin432 i) j=
      actualOldOrdinaryFineAliasPhase432 s.L p l rr*F p l (actualOldOrdinaryPlusSpin432 i)
    rw [(hF' l i).1,actualOldOrdinaryAliasPhaseExisting432]
    ring
  · let i:Fin 2:=⟨r.2.val-2,by have hi2:=r.2.isLt;omega⟩
    have he:r.2=actualOldOrdinaryMinusSpin432 i:=by
      apply Fin.ext;change r.2.val=i.val+2;dsimp [i];omega
    rcases r with ⟨rr,sp⟩
    change sp=actualOldOrdinaryMinusSpin432 i at he
    rw [he]
    rw [(hread i).2]
    congr 1
    apply Finset.sum_congr rfl;intro l _
    change actualAliasPhysicalPhase432 s.L p l rr*t l*(X l*ᵥ(fun k=>H (actualOldOrdinaryPlusSpin432 k) j)) i=
      actualOldOrdinaryFineAliasPhase432 s.L p l rr*F p l (actualOldOrdinaryMinusSpin432 i)
    rw [(hF' l i).2,actualOldOrdinaryAliasPhaseExisting432]
    ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistoryHoleCoefficientAE432
