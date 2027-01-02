import ActualOldOrdinaryAliasGraphActualAugmented432
import ActualOldOrdinaryAliasGraphVectorReads432
import ActualOldOrdinaryAugmentedGraphVectorSolve432
/-! Actual same compression rows on occupied and empty graphs have
zero homogeneous kernel, via actual recurrence and the genuine
2×2 graph inverse. No independent inverse of the physical Gram. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryAliasAugmentedKernel432(L m:ℕ)(p:HistMomentum)
    (X:HistAlias L→Matrix (Fin 2) (Fin 2) ℂ)(Xc Y:Matrix (Fin 2) (Fin 2) ℂ)
    (hGraph:Xc=∑l,(actualOldOrdinaryVariableAliasT432 L m p l)^2 • X l)
    (hUnit:IsUnit (1+Xc*Y).det)
    (a:HistAlias L×Fin 2→ℂ)(b:Fin 2→ℂ)
    (h0:actualOldOrdinaryVariableAFAlias432 L m p*ᵥactualOldOrdinaryFineGraphJoin432 L X a+
      actualOldOrdinaryVariableAGAlias432 L m p*ᵥactualOldOrdinaryCoarseEmptyJoin432 Y b=0):
    a=0 ∧ b=0:=by
  let t:=actualOldOrdinaryVariableAliasT432 L m p
  let XX:=actualOldOrdinaryAliasGraphDiag432 X
  let U:=actualOldOrdinaryAliasGraphUp432 t
  let D:=actualOldOrdinaryAliasGraphDown432 t
  have hGc:Xc=D*XX*U:=hGraph.trans (actualOldOrdinaryAliasGraphCompression432 X t).symm
  have hf:a-(U*Y)*ᵥ b=0:=by
    funext r
    have h:=congrFun h0 (.inl (actualOldOrdinaryActualFinePlusIndex432 L r.1 r.2))
    rw [actualOldOrdinaryActualAugmentedFinePlus432 L m p X Y a b] at h
    change a r-((U*Y)*ᵥ b) r=0
    rw [←Matrix.mulVec_mulVec,actualOldOrdinaryAliasGraphUpRead432]
    exact h
  have hg:(D*XX)*ᵥ a+b=0:=by
    funext i
    have h:=congrFun h0 (.inr (actualOldOrdinaryActualCoarseMinusIndex432 i))
    rw [actualOldOrdinaryActualAugmentedCoarseMinus432 L m p X Y a b] at h
    change ((D*XX)*ᵥ a) i+b i=0
    rw [←Matrix.mulVec_mulVec,actualOldOrdinaryAliasGraphDownRead432]
    dsimp only [XX]
    simp_rw [actualOldOrdinaryAliasGraphDiagRead432]
    exact h
  exact actualOldOrdinaryAugmentedGraphVectorKernel432 XX U D Xc Y hGc hUnit a b hf hg
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryAliasAugmentedKernel432
