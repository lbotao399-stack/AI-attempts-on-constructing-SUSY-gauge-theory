import ActualOldOrdinaryHistoryGramRealUnit432
import ActualOldOrdinaryHistoryAllRealPunctures432
/-! Actual same alias Gram Hermitian on the real punctured cube,
from true incoming/outgoing projection laws and real t maps. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix ComplexConjugate
set_option maxHeartbeats 1500000
theorem actualOldOrdinaryGramAliasRealHermitian432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hodd:∀a∈s::tail,a.L%2=1)
    (x:Fin 4→ℝ)(hx:∀i,|x i|≤Real.pi)(h0:x≠0):
    let p:=actualHistoryRealEmbed432 x
    (actualOldOrdinaryHistoryGramAlias432 s tail p)ᴴ=actualOldOrdinaryHistoryGramAlias432 s tail p:=by
  let p:=actualHistoryRealEmbed432 x
  let L:=s.L
  let P:=fun l:HistAlias L=>actualOldOrdinaryVariableSpinProjectionLiteral432 tail (histAliasMomentum L p l)
  let Pa:=actualOldOrdinaryCellAliasBandDiagonal432 L P
  let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  let F:=actualOldOrdinaryVariableAFAlias432 L (s.J-1) p
  let G:=actualOldOrdinaryVariableAGAlias432 L (s.J-1) p
  have hp:∀i,conj (p i)=p i:=by intro i;simp [p,actualHistoryRealEmbed432]
  have hTail:∀a∈tail,a.L%2=1:=fun a ha=>hodd a (List.mem_cons_of_mem s ha)
  obtain ⟨hD,hH,hDl,hHl⟩:=actualOldOrdinaryHistoryAllRealPunctures432 s tail hodd x hx h0
  have hPc(l:HistAlias L):=actualOldOrdinaryVariableProjectionRealLaws432 tail hTail
    (histAliasMomentum L p l) (actualOldOrdinaryAliasMomentumReal432 L p l hp) (hDl l) (hHl l)
  have hHc:=actualOldOrdinaryVariableProjectionRealLaws432 (s::tail) hodd p hp hD hH
  have hPa:=actualOldOrdinaryAliasBandProjectionLaws432 L P (fun l=>(hPc l).1) (fun l=>(hPc l).2.1)
  have hPah:Paᴴ=Pa:=hPa.2
  have hCh:(1-H)ᴴ=1-H:=by rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hHc.2.1]
  have hTr:=actualOldOrdinaryAliasAugmentedReal432 L (s.J-1) (hodd s (List.mem_cons_self ..)) p hp
  change Fᵀ=Fᴴ ∧ Gᵀ=Gᴴ at hTr
  change (F*Pa*Fᵀ+G*(1-H)*Gᵀ)ᴴ=F*Pa*Fᵀ+G*(1-H)*Gᵀ
  rw [hTr.1,hTr.2,Matrix.conjTranspose_add]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hPah,hCh,Matrix.mul_assoc]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryGramAliasRealHermitian432
