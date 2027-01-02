import ActualOldOrdinaryHistoryEndsAlias432
import ActualOldOrdinaryHistoryGramRealUnit432
import ActualOldOrdinaryVariableProjectionGraphRange432
import ActualOldOrdinaryAliasGraphDecompose432
import ActualOldOrdinaryEndNormalVector432
import ActualOldOrdinaryAliasHoleGraphSolve432
/-! Exact reconstructed original Eh (Eq5) in the actual alias basis
on real punctured slice, not an independently fitted graph. Same
true Gram-derived K, actual AG,H, original occupied graph. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators ComplexConjugate
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryHistoryHoleAliasGraph432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hodd:∀a∈s::tail,a.L%2=1)
    (hM:actualOldOrdinarySpinWidthLiteral432 tail%2=1)
    (p:HistMomentum)(hp:∀i,conj (p i)=p i)
    (hD:actualOldOrdinarySpinPrincipalDLiteral432 (s::tail) p≠0)
    (hH:actualOldOrdinaryVariableSpinHden432 (s::tail) p≠0)
    (hDl:∀l:HistAlias s.L,actualOldOrdinarySpinPrincipalDLiteral432 tail (histAliasMomentum s.L p l)≠0)
    (hHl:∀l:HistAlias s.L,actualOldOrdinaryVariableSpinHden432 tail (histAliasMomentum s.L p l)≠0)
    (z:Fin 4→ℂ):
    let L:=s.L
    let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
    let X:=fun l:HistAlias L=>actualOldOrdinaryPaperGraphX432 (fun i=>
      actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 i) (histAliasMomentum L p l))
    actualOldOrdinaryHistoryEhAlias432 s tail p*ᵥ z=
      actualOldOrdinaryFineGraphJoin432 L X (fun r=>
        actualOldOrdinaryVariableAliasT432 L (s.J-1) p r.1*actualOldOrdinarySpinPlusRead432 (H*ᵥ z) r.2):=by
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
  let F:=actualOldOrdinaryVariableAFAlias432 L m p
  let G:=actualOldOrdinaryVariableAGAlias432 L m p
  let K:=actualOldOrdinaryHistoryKAlias432 s tail p
  let T:=actualOldOrdinaryHistoryTAlias432 s tail p
  let zH:=H*ᵥ z
  let u:=K*ᵥ (G*ᵥ zH)
  let v:=T*ᵥ (G*ᵥ zH)
  have hLodd:=hodd s (List.mem_cons_self ..)
  have hTail:∀a∈tail,a.L%2=1:=fun a ha=>hodd a (List.mem_cons_of_mem s ha)
  have hPc(l:HistAlias L):=actualOldOrdinaryVariableProjectionRealLaws432 tail hTail
    (histAliasMomentum L p l) (actualOldOrdinaryAliasMomentumReal432 L p l hp) (hDl l) (hHl l)
  have hHc:=actualOldOrdinaryVariableProjectionRealLaws432 (s::tail) hodd p hp hD hH
  have hPa:=actualOldOrdinaryAliasBandProjectionLaws432 L P (fun l=>(hPc l).1) (fun l=>(hPc l).2.1)
  have hC:(1-H)*(1-H)=1-H:=by
    have hh:H*H=H:=hHc.1
    rw [sub_mul,one_mul,mul_sub,mul_one,hh,sub_self,sub_zero]
  have hGraph:Xc=∑l,(actualOldOrdinaryVariableAliasT432 L m p l)^2 • X l:=
    (actualOldOrdinaryVariableGraphTransfer432 s tail hLodd hM p).1
  have hY:Xcᴴ=Yc:=hHc.2.2.1
  have hCUnit:IsUnit (1+Xc*Yc).det:=by rw [←hY];exact (actualOldOrdinaryRealGraphCoarseUnit432 Xc).2
  have hdet:=actualOldOrdinaryHistoryGramRealUnit432 s tail hodd hM p hp hD hH hDl hHl
  have hUV:=actualOldOrdinaryEndNormalVector432 Pa (1-H) F Fᵀ G Gᵀ hPa.1 hC hdet (G*ᵥ zH)
  change Pa*ᵥu=u ∧ (1-H)*ᵥv=v ∧ F*ᵥu+G*ᵥv=G*ᵥzH at hUV
  let a:=fun r:HistAlias L×Fin 2=>u (r.1,actualOldOrdinaryPlusSpin432 r.2)
  let b:=actualOldOrdinarySpinMinusRead432 v
  have hu:u=actualOldOrdinaryFineGraphJoin432 L X a:=
    actualOldOrdinaryAliasOccupiedDecompose432 L P X
      (fun l w=>(actualOldOrdinaryVariableProjectionGraphRange432 tail (histAliasMomentum L p l)
        (hDl l) (hHl l) w).1) u hUV.1
  have hv:v=actualOldOrdinaryCoarseEmptyJoin432 Yc b:=
    actualOldOrdinaryAliasEmptyDecompose432 H Yc
      (fun w=>(actualOldOrdinaryVariableProjectionGraphRange432 (s::tail) p hD hH w).2) v hUV.2.1
  have hzH:actualOldOrdinarySpinMinusRead432 zH=Xc*ᵥactualOldOrdinarySpinPlusRead432 zH:=
    (actualOldOrdinaryVariableProjectionGraphRange432 (s::tail) p hD hH z).1
  have hEq:=hUV.2.2
  rw [hu,hv] at hEq
  have ha:=actualOldOrdinaryAliasHoleGraphSolve432 L m p X Xc Yc hGraph hCUnit zH hzH a b hEq
  change actualOldOrdinaryHistoryEhAlias432 s tail p*ᵥ z=_
  have he:actualOldOrdinaryHistoryEhAlias432 s tail p*ᵥ z=u:=by
    unfold actualOldOrdinaryHistoryEhAlias432
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  rw [he,hu,ha.1]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistoryHoleAliasGraph432
