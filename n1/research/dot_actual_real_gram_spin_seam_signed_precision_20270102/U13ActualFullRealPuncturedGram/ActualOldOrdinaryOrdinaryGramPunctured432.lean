import ActualOldOrdinaryHistoryGramRealUnit432
import ActualOldOrdinaryRealProjectionPunctured432
import ActualHistoryCenteredAliasGeometry432
/-! Actual original reconstructed alias Gram is invertible at
every nonzero real p in the centered cube, no arbitrary per-alias
puncture callback. Actual real aliases are embedded from their real
parts and each nonzero, then original actual D/Hden real lower.
The actual alias point p=0 is kept separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators ComplexConjugate
set_option maxHeartbeats 1500000

theorem actualOldOrdinarySpinWidthOddFromSteps432(steps:List ActualOrdinaryHistoryStep)
    (hodd:∀a∈steps,a.L%2=1):actualOldOrdinarySpinWidthLiteral432 steps%2=1:=by
  induction steps with
  | nil=>rfl
  | cons s tail ih=>
    change (s.L*actualOldOrdinarySpinWidthLiteral432 tail)%2=1
    rw [Nat.mul_mod,hodd s (List.mem_cons_self ..),ih (fun a ha=>hodd a (List.mem_cons_of_mem s ha))]

theorem actualOldOrdinaryHistoryGramPunctured432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hodd:∀a∈s::tail,a.L%2=1)
    (x:Fin 4→ℝ)(hx:∀i,|x i|≤Real.pi)(h0:x≠0):
    IsUnit (actualOldOrdinaryHistoryGramAlias432 s tail (actualHistoryRealEmbed432 x)).det:=by
  let p:=actualHistoryRealEmbed432 x
  let L:=s.L
  have hLodd:=hodd s (List.mem_cons_self ..)
  have hTail:∀a∈tail,a.L%2=1:=fun a ha=>hodd a (List.mem_cons_of_mem s ha)
  have hM:=actualOldOrdinarySpinWidthOddFromSteps432 tail hTail
  have hp:∀i,conj (p i)=p i:=by intro i;simp [p,actualHistoryRealEmbed432]
  have hx':∀i,|x i|≤3*Real.pi/2:=fun i=>(hx i).trans (by linarith [Real.pi_pos])
  have hP:=actualOldOrdinaryRealPuncturedDen432 (s::tail) hodd x hx' h0
  have hFine(l:HistAlias L):
      actualOldOrdinarySpinPrincipalDLiteral432 tail (histAliasMomentum L p l)≠0 ∧
      actualOldOrdinaryVariableSpinHden432 tail (histAliasMomentum L p l)≠0:=by
    let q:=histAliasMomentum L p l
    let y:=fun i=>(q i).re
    have hy:∀i,|y i|≤3*Real.pi/2:=fun i=>actualHistAliasRealUpper432 L hLodd p l i (by
      simpa [p,actualHistoryRealEmbed432] using hx' i)
    have hq:actualHistoryRealEmbed432 y=q:=by
      funext i
      exact Complex.conj_eq_iff_re.mp (actualOldOrdinaryAliasMomentumReal432 L p l hp i)
    have hq0:q≠0:=actualOldOrdinaryRealAliasNonzero432 L s.hL x hx h0 l
    have hy0:y≠0:=by intro he;apply hq0; rw [←hq,he];funext i;simp [actualHistoryRealEmbed432]
    have hh:=actualOldOrdinaryRealPuncturedDen432 tail hTail y hy hy0
    rwa [hq] at hh
  exact actualOldOrdinaryHistoryGramRealUnit432 s tail hodd hM p hp hP.1 hP.2
    (fun l=>(hFine l).1) (fun l=>(hFine l).2)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinarySpinWidthOddFromSteps432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistoryGramPunctured432
