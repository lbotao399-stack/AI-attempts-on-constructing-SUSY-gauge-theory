import ActualOldOrdinaryVariableBandGraphBlocks432
import ActualOldOrdinaryVariableAliasTransferBounds432
/-! Actual variable ordinary graph recurrence Xc=sum_l t_l² X_l,
Yc=sum_l t_l² Y_l using the same true J−1 stored ordered box
transfer and actual original Wilson graph, in Paper chirality.
No independent fitted graph or absolute-square complex replacement. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex Step17Source.Occupied.Marked
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryPaperGraphXSum432{I:Type*}[Fintype I]
    (a:I→ℂ)(v:I→Fin 4→ℂ):
    actualOldOrdinaryPaperGraphX432 (fun i=>∑l,a l*v l i)=
      ∑l,a l • actualOldOrdinaryPaperGraphX432 (v l):=by
  ext i j
  simp only [actualOldOrdinaryPaperGraphX432,actualOldOrdinaryPaperGBlock432,
    Matrix.submatrix_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem actualOldOrdinaryPaperGraphYSum432{I:Type*}[Fintype I]
    (a:I→ℂ)(v:I→Fin 4→ℂ):
    actualOldOrdinaryPaperGraphY432 (fun i=>∑l,a l*v l i)=
      ∑l,a l • actualOldOrdinaryPaperGraphY432 (v l):=by
  ext i j
  simp only [actualOldOrdinaryPaperGraphY432,actualOldOrdinaryPaperGBlock432,
    Matrix.submatrix_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem actualOldOrdinaryVariableAliasTSquared432(L m:ℕ)(hL:0<L)(p:HistMomentum)(l:HistAlias L):
    actualOldOrdinaryVariableAliasT432 L m p l^2=
      (histBox L (histAliasMomentum L p l)^m)^2/(L:ℂ):=by
  unfold actualOldOrdinaryVariableAliasT432
  have hs:(((Real.sqrt L:ℝ):ℂ))^2=(L:ℂ):=by
    exact_mod_cast Real.sq_sqrt (by positivity : 0≤(L:ℝ))
  rw [mul_pow,inv_pow,hs,div_eq_mul_inv,mul_comm]

theorem actualOldOrdinaryVariableGraphTransfer432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hL:s.L%2=1)(hM:actualOldOrdinarySpinWidthLiteral432 tail%2=1)
    (p:HistMomentum):
    let v:=fun i=>actualOldOrdinarySpinGraphAlias432 (s::tail) (actualOldOrdinaryBandKernelLiteral432 i) p
    let vl:=fun (l:HistAlias s.L) i=>actualOldOrdinarySpinGraphAlias432 tail
      (actualOldOrdinaryBandKernelLiteral432 i) (histAliasMomentum s.L p l)
    let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p
    actualOldOrdinaryPaperGraphX432 v=∑l,t l^2 • actualOldOrdinaryPaperGraphX432 (vl l) ∧
    actualOldOrdinaryPaperGraphY432 v=∑l,t l^2 • actualOldOrdinaryPaperGraphY432 (vl l):=by
  dsimp
  let vl:=fun (l:HistAlias s.L) i=>actualOldOrdinarySpinGraphAlias432 tail
      (actualOldOrdinaryBandKernelLiteral432 i) (histAliasMomentum s.L p l)
  let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p
  have hv:(fun i=>actualOldOrdinarySpinGraphAlias432 (s::tail) (actualOldOrdinaryBandKernelLiteral432 i) p)=
      (fun i=>∑l,t l^2*vl l i):=by
    funext i
    rw [actualOldOrdinarySpinGraphAliasGrouping432 s tail hL hM]
    simp only [t,vl,actualOldOrdinaryVariableAliasTSquared432 s.L (s.J-1) s.hL]
  rw [hv]
  exact ⟨actualOldOrdinaryPaperGraphXSum432 (fun l=>t l^2) vl,
    actualOldOrdinaryPaperGraphYSum432 (fun l=>t l^2) vl⟩
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperGraphXSum432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperGraphYSum432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableAliasTSquared432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableGraphTransfer432
