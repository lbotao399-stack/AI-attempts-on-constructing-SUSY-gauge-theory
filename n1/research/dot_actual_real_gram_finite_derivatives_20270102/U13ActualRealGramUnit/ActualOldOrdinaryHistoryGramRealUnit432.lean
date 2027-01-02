import ActualOldOrdinaryHistoryGramAlias432
import ActualOldOrdinaryAliasAugmentedSurjective432
import ActualOldOrdinaryAliasBandProjectionLaws432
import ActualOldOrdinaryAliasAugmentedReal432
import ActualOldOrdinaryVariableProjectionRealLaws432
import ActualOldOrdinaryRealGraphCoarseUnit432
import ActualOldOrdinaryEndGramRealUnit432
import ActualOldOrdinaryVariableGraphTransfer432
/-! True reconstructed original actual alias Gram real unit from
the same literal band graph, actual AF/AG, true alias recurrence
and two dimensional positive graph denominator. Explicit actual
real punctured branch guards (fine alias and coarse) only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators ComplexConjugate
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryHistoryGramRealUnit432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hodd:∀a∈s::tail,a.L%2=1)
    (hM:actualOldOrdinarySpinWidthLiteral432 tail%2=1)
    (p:HistMomentum)(hp:∀i,conj (p i)=p i)
    (hD:actualOldOrdinarySpinPrincipalDLiteral432 (s::tail) p≠0)
    (hH:actualOldOrdinaryVariableSpinHden432 (s::tail) p≠0)
    (hDl:∀l:HistAlias s.L,actualOldOrdinarySpinPrincipalDLiteral432 tail (histAliasMomentum s.L p l)≠0)
    (hHl:∀l:HistAlias s.L,actualOldOrdinaryVariableSpinHden432 tail (histAliasMomentum s.L p l)≠0):
    IsUnit (actualOldOrdinaryHistoryGramAlias432 s tail p).det:=by
  let L:=s.L
  let m:=s.J-1
  let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  let P:=fun l:HistAlias L=>actualOldOrdinaryVariableSpinProjectionLiteral432 tail (histAliasMomentum L p l)
  let Pa:=actualOldOrdinaryCellAliasBandDiagonal432 L P
  let X:=fun l:HistAlias L=>actualOldOrdinaryPaperGraphX432 (fun i=>
    actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 i) (histAliasMomentum L p l))
  let Xc:=actualOldOrdinaryPaperGraphX432 (fun i=>actualOldOrdinarySpinGraphAlias432 (s::tail)
    (actualOldOrdinaryBandKernelLiteral432 i) p)
  let Yc:=actualOldOrdinaryPaperGraphY432 (fun i=>actualOldOrdinarySpinGraphAlias432 (s::tail)
    (actualOldOrdinaryBandKernelLiteral432 i) p)
  have hLodd:=hodd s (List.mem_cons_self ..)
  have hTail:∀a∈tail,a.L%2=1:=fun a ha=>hodd a (List.mem_cons_of_mem s ha)
  have hPc(l:HistAlias L):=actualOldOrdinaryVariableProjectionRealLaws432 tail hTail
    (histAliasMomentum L p l) (actualOldOrdinaryAliasMomentumReal432 L p l hp) (hDl l) (hHl l)
  have hHc:=actualOldOrdinaryVariableProjectionRealLaws432 (s::tail) hodd p hp hD hH
  have hPa:=actualOldOrdinaryAliasBandProjectionLaws432 L P (fun l=>(hPc l).1) (fun l=>(hPc l).2.1)
  have hC:(1-H)*(1-H)=1-H:=by
    have hh:H*H=H:=hHc.1
    rw [sub_mul,one_mul,mul_sub,mul_one,hh,sub_self,sub_zero]
  have hCh:(1-H)ᴴ=1-H:=by rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hHc.2.1]
  have hGraph:Xc=∑l,(actualOldOrdinaryVariableAliasT432 L m p l)^2 • X l:=
    (actualOldOrdinaryVariableGraphTransfer432 s tail hLodd hM p).1
  have hY:Xcᴴ=Yc:=hHc.2.2.1
  have hCUnit:IsUnit (1+Xc*Yc).det:=by rw [←hY];exact (actualOldOrdinaryRealGraphCoarseUnit432 Xc).2
  have hSurj:=actualOldOrdinaryAliasAugmentedSurjective432 L m p P H X Xc Yc
    (fun l=>(hPc l).2.2.2.1) (hHc.2.2.2.2) hGraph hCUnit
  have hGram:=actualOldOrdinaryEndGramRealUnit432 Pa (1-H)
    (actualOldOrdinaryVariableAFAlias432 L m p) (actualOldOrdinaryVariableAGAlias432 L m p)
    hPa.1 hC hPa.2 hCh hSurj
  have hTr:=actualOldOrdinaryAliasAugmentedReal432 L m hLodd p hp
  change IsUnit (actualOldOrdinaryVariableAFAlias432 L m p*Pa*(actualOldOrdinaryVariableAFAlias432 L m p)ᵀ+
    actualOldOrdinaryVariableAGAlias432 L m p*(1-H)*(actualOldOrdinaryVariableAGAlias432 L m p)ᵀ).det
  rw [hTr.1,hTr.2]
  exact hGram.2

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistoryGramRealUnit432
