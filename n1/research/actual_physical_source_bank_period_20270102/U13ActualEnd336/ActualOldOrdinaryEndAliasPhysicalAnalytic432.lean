import ActualOldOrdinaryRegularEndAliasUniformStrip432
import ActualOldOrdinaryHistoryParticleCoefficientAE432
import ActualOldOrdinaryVariableBandAnalytic432
/-! Entire actual finite alias phase; analytic physical sum
when each genuine bank entry is analytic. Odd centered alias
reflection preserves exact weight, negative p preserves box.
Thus the genuine reflected particle row bank has the same
before-L envelope and analyticity. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1200000

theorem actualOldOrdinaryAliasWeightReflect432(L m:ℕ)(hodd:L%2=1)(l:HistAlias L):
    actualHistAliasWeight432 L m (actualOldOrdinaryAliasReflect432 L l)=actualHistAliasWeight432 L m l:=by
  unfold actualHistAliasWeight432
  apply Finset.prod_congr rfl
  intro i _
  unfold actualHistAliasRealOffset432
  rw [actualOldOrdinaryAliasReflectOffset432 L hodd,Int.cast_neg,abs_neg]

theorem actualOldOrdinaryComplexBoxNeg432(w:ℝ)(p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w):
    -p∈actualHistoryComplexBox432 w:=by
  intro i
  simpa only [Pi.neg_apply,Complex.neg_re,Complex.neg_im,abs_neg] using hp i

theorem actualOldOrdinaryPhysicalAliasSymbolDifferentiable432(L:ℕ)
    (F:HistMomentum→HistAlias L→Fin 4→ℂ)(r:ActualOldOrdinaryFineCell432 L)(p:HistMomentum)
    (hF:∀l,DifferentiableAt ℂ (fun x=>F x l r.2) p):
    DifferentiableAt ℂ (actualOldOrdinaryEndAliasSymbol432 L F r) p:=by
  have hphase(l:HistAlias L):DifferentiableAt ℂ (fun x=>actualOldOrdinaryFineAliasPhase432 L x l r.1) p:=by
    unfold actualOldOrdinaryFineAliasPhase432
    have ha(i:Fin 4):DifferentiableAt ℂ (fun x:HistMomentum=>histAliasMomentum L x l i) p:=by
      exact ((differentiable_apply i).comp (actualOldOrdinaryAliasDifferentiable432 L l)).differentiableAt
    fun_prop
  unfold actualOldOrdinaryEndAliasSymbol432 actualOldOrdinaryAliasInverse432
  have hs:DifferentiableAt ℂ (fun x=>∑l:HistAlias L,actualOldOrdinaryFineAliasPhase432 L x l r.1*F x l r.2) p:=by
    apply DifferentiableAt.fun_sum
    intro l _
    exact (hphase l).mul (hF l)
  change DifferentiableAt ℂ (fun x:HistMomentum=>(∑l:HistAlias L,actualOldOrdinaryFineAliasPhase432 L x l r.1*F x l r.2)/(L:ℂ)^2) p
  simp only [div_eq_mul_inv]
  exact hs.mul (differentiableAt_const _)

theorem actualOldOrdinaryParticleReflectedAliasDifferentiable432(L:ℕ)
    (F:HistMomentum→HistAlias L→Fin 4→ℂ)(p:HistMomentum)(l:HistAlias L)(k:Fin 4)
    (hF:DifferentiableAt ℂ (fun x=>F x (actualOldOrdinaryAliasReflect432 L l) k) (-p)):
    DifferentiableAt ℂ (fun x=>actualOldOrdinaryParticleReflectedAlias432 L F x l k) p:=by
  exact hF.comp p (differentiableAt_id.neg)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryAliasWeightReflect432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryComplexBoxNeg432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryPhysicalAliasSymbolDifferentiable432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryParticleReflectedAliasDifferentiable432
