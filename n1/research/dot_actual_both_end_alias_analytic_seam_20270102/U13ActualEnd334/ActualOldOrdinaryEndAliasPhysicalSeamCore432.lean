import ActualOldOrdinaryRegularEndAliasSeam432
import ActualOldOrdinaryHistoryParticleCoefficientAE432
/-! Physical summed alias seam. Hole uses true positive fine
phase, particle row uses true inverse fine phase. Exact reflection
identity yields positive fine phase on reflected alias bank at −p.
No assumption of periodicity of each fixed alias separately. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1500000

def actualOldOrdinaryParticleInverseSymbol432(L:ℕ)(F:HistMomentum→HistAlias L→Fin 4→ℂ)
    (r:ActualOldOrdinaryFineCell432 L)(p:HistMomentum):ℂ:=
  (∑l:HistAlias L,(actualAliasPhysicalPhase432 L p l r.1)⁻¹*F p l r.2)/(L:ℂ)^2

theorem actualOldOrdinaryParticleInverseReflectedSymbol432(L:ℕ)(hL:0<L)(hodd:L%2=1)
    (F:HistMomentum→HistAlias L→Fin 4→ℂ)(r:ActualOldOrdinaryFineCell432 L)(p:HistMomentum):
    actualOldOrdinaryParticleInverseSymbol432 L F r p=
      actualOldOrdinaryEndAliasSymbol432 L (actualOldOrdinaryParticleReflectedAlias432 L F) r (-p):=by
  unfold actualOldOrdinaryParticleInverseSymbol432 actualOldOrdinaryEndAliasSymbol432
  have hbank:(fun l=>actualOldOrdinaryParticleReflectedAlias432 L F (-p) l r.2)=
    (fun l=>F p (actualOldOrdinaryAliasReflect432 L l) r.2):=by
    funext l;simp [actualOldOrdinaryParticleReflectedAlias432]
  rw [hbank,←actualOldOrdinaryAliasInverseOppositePhase432 L hL hodd p (fun l=>F p l r.2) r.1]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [←actualOldOrdinaryAliasPhaseExisting432]
  unfold actualOldOrdinaryFineAliasPhase432
  rw [←Complex.exp_neg]
  congr 2
  ring

theorem actualOldOrdinaryEndAliasPhysicalSeamCore432(L:ℕ)(hL:1<L)
    (F:HistMomentum→HistAlias L→Fin 4→ℂ)(r:ActualOldOrdinaryFineCell432 L)
    (p:HistMomentum)(axis:Fin 4)
    (hF:∀l:HistAlias L,F (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) l r.2=
      F p (actualHistoryAliasShift432 L (by omega) axis l) r.2):
    actualOldOrdinaryEndAliasSymbol432 L F r (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualOldOrdinaryEndAliasSymbol432 L F r p ∧
    actualOldOrdinaryParticleInverseSymbol432 L F r (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualOldOrdinaryParticleInverseSymbol432 L F r p:=by
  constructor
  · unfold actualOldOrdinaryEndAliasSymbol432 actualOldOrdinaryAliasInverse432
    congr 1
    conv_rhs => rw [←Equiv.sum_comp (actualHistoryAliasShift432 L (by omega) axis)]
    apply Finset.sum_congr rfl
    intro l _
    dsimp only []
    rw [hF l,actualOldOrdinaryAliasPhaseExisting432,actualOldOrdinaryAliasPhaseExisting432,
      actualOldOrdinaryAliasPhaseComplexSeam432 L hL p axis l r.1]
  · unfold actualOldOrdinaryParticleInverseSymbol432
    congr 1
    conv_rhs => rw [←Equiv.sum_comp (actualHistoryAliasShift432 L (by omega) axis)]
    apply Finset.sum_congr rfl
    intro l _
    rw [hF l,actualOldOrdinaryAliasPhaseComplexSeam432 L hL p axis l r.1]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryParticleInverseReflectedSymbol432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryEndAliasPhysicalSeamCore432
