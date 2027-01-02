import ActualOldOrdinaryGramBoundedSurjectionFloor432
import ActualOldOrdinaryGramActualPrimitivePrices432
import ActualOldOrdinaryGramAugmentedQuantitative432
import ActualOldOrdinaryHistoryGramRealUnit432
import ActualOldOrdinaryHistoryAllRealPunctures432
import ActualOldOrdinaryOrdinaryGramPunctured432
/-! Actual original reconstructed variable-history alias Gram
quantitative real lower at every nonzero centered real p. All
actual primitive bounds, graph, projection and actual t-lift
supplied; fixed J constant independent higher widths. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators Matrix.Norms.L2Operator ComplexConjugate
set_option maxHeartbeats 2500000

def actualOldOrdinaryHistoryGramQuantitativeConstant432(J:ℕ):ℝ:=
  2*actualOldOrdinaryGramSolveConst432 (actualOldOrdinaryGramPrimitiveConstant432 J)

theorem actualOldOrdinaryHistoryGramAliasQuantitativeReal432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hAd:ActualOldOrdinarySpinAdmitted432 (s::tail))
    (hm:1≤s.J-1)(hodd:∀a∈s::tail,a.L%2=1)
    (x:Fin 4→ℝ)(hx:∀i,|x i|≤Real.pi)(h0:x≠0)
    (v:ActualOldOrdinaryCompression432 s.L→ℂ):
    let C:=actualOldOrdinaryHistoryGramQuantitativeConstant432 s.J
    let p:=actualHistoryRealEmbed432 x
    0<C ∧
      (actualOldOrdinaryGramL2Vec432 v/(C*(s.L:ℝ)))^2≤
        (dotProduct (star v) (actualOldOrdinaryHistoryGramAlias432 s tail p*ᵥ v)).re:=by
  let p:=actualHistoryRealEmbed432 x
  let L:=s.L
  let m:=s.J-1
  let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  let P:=fun l:HistAlias L=>actualOldOrdinaryVariableSpinProjectionLiteral432 tail (histAliasMomentum L p l)
  let Pa:=actualOldOrdinaryCellAliasBandDiagonal432 L P
  let X:=fun l:HistAlias L=>actualOldOrdinaryPaperGraphX432 (fun i=>
    actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 i) (histAliasMomentum L p l))
  let vc:=fun i=>actualOldOrdinarySpinGraphAlias432 (s::tail) (actualOldOrdinaryBandKernelLiteral432 i) p
  let Xc:=actualOldOrdinaryPaperGraphX432 vc
  let Yc:=actualOldOrdinaryPaperGraphY432 vc
  let r:ℝ:=∑i:Fin 4,‖vc i‖^2
  let C0:=actualOldOrdinaryGramPrimitiveConstant432 s.J
  let C:=actualOldOrdinaryHistoryGramQuantitativeConstant432 s.J
  let D:=2*actualOldOrdinaryNonprincipalGraphConstant432 s.J 0*(s.L:ℝ)
  have hLodd:=hodd s (List.mem_cons_self ..)
  have hTail:∀a∈tail,a.L%2=1:=fun a ha=>hodd a (List.mem_cons_of_mem s ha)
  have hM:=actualOldOrdinarySpinWidthOddFromSteps432 tail hTail
  have hp:∀i,conj (p i)=p i:=by intro i;simp [p,actualHistoryRealEmbed432]
  have hx':∀i,|(p i).re|≤3*Real.pi/2:=by
    intro i
    have hh:|x i|≤3*Real.pi/2:=(hx i).trans (by linarith [Real.pi_pos])
    simpa [p,actualHistoryRealEmbed432] using hh
  obtain ⟨hD,hH,hDl,hHl⟩:=actualOldOrdinaryHistoryAllRealPunctures432 s tail hodd x hx h0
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
  have hUnit:IsUnit (1+Xc*Yc).det:=by rw [←hY];exact (actualOldOrdinaryRealGraphCoarseUnit432 Xc).2
  have hvc:∀i,conj (vc i)=vc i:=actualOldOrdinaryVariableGraphReal432 (s::tail) hodd p hp
  have hXY:Xc*Yc=(r:ℂ)•1:=by
    dsimp [Xc,Yc];rw [actualOldOrdinaryPaperGraphXY432,actualOldOrdinaryGramRealDot432 vc hvc];rfl
  have hprim:=actualOldOrdinaryGramActualPrimitivePrices432 s tail hAd hm hodd p hp hx'
  obtain ⟨hC0,ht,hTcap,hIcap,hD0,hDcap,hX⟩:=hprim
  have hSurj:=actualOldOrdinaryGramAugmentedQuantitative432 L m s.hL p P H X Xc Yc
    (fun l=>(hPc l).2.2.2.1) hHc.2.2.2.2 hGraph hUnit
    r C0 D (by unfold r;positivity) hC0 hD0 hY.symm hXY ht hTcap hIcap hDcap hX
  have hCpos:0<C:=by
    unfold C actualOldOrdinaryHistoryGramQuantitativeConstant432 actualOldOrdinaryGramSolveConst432
      actualOldOrdinaryGramSolveAConst432 actualOldOrdinaryGramSolveBConst432 actualOldOrdinaryGramSolveRConst432
    have hC0':0≤actualOldOrdinaryGramPrimitiveConstant432 s.J:=by linarith
    positivity
  have hLr:0<(L:ℝ):=by exact_mod_cast s.hL
  have hTr:=actualOldOrdinaryAliasAugmentedReal432 L m hLodd p hp
  have hfloor:=actualOldOrdinaryGramBoundedSurjectionFloor432 Pa (1-H)
    (actualOldOrdinaryVariableAFAlias432 L m p) (actualOldOrdinaryVariableAGAlias432 L m p)
    hPa.2 hCh hPa.1 hC (C*(L:ℝ)) (by positivity) hSurj v
  refine ⟨hCpos,?_⟩
  change (actualOldOrdinaryGramL2Vec432 v/(C*(L:ℝ)))^2≤
    (dotProduct (star v) ((actualOldOrdinaryVariableAFAlias432 L m p*Pa*(actualOldOrdinaryVariableAFAlias432 L m p)ᵀ+
    actualOldOrdinaryVariableAGAlias432 L m p*(1-H)*(actualOldOrdinaryVariableAGAlias432 L m p)ᵀ)*ᵥ v)).re
  rw [hTr.1,hTr.2]
  exact hfloor
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistoryGramAliasQuantitativeReal432
