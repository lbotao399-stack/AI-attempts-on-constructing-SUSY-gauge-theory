import ActualOldOrdinaryAliasGraphActualAugmented432
import ActualOldOrdinaryAliasAGReads432
import ActualOldOrdinaryAliasGraphVectorReads432
import ActualOldOrdinaryAugmentedGraphVectorSolve432
/-! Original Eq5 hole normal system on the actual occupied and
empty graphs. The same AG read of a true occupied coarse vector
has fine-plus U z and coarse-minus Xc z, hence unique solution
(a,b)=(U z,0). No bound nor substituted alias representative. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryAliasHoleGraphSolve432(L m:ℕ)(p:HistMomentum)
    (X:HistAlias L→Matrix (Fin 2) (Fin 2) ℂ)(Xc Y:Matrix (Fin 2) (Fin 2) ℂ)
    (hGraph:Xc=∑l,(actualOldOrdinaryVariableAliasT432 L m p l)^2 • X l)
    (hUnit:IsUnit (1+Xc*Y).det)(z:Fin 4→ℂ)
    (hz:actualOldOrdinarySpinMinusRead432 z=Xc*ᵥactualOldOrdinarySpinPlusRead432 z)
    (a:HistAlias L×Fin 2→ℂ)(b:Fin 2→ℂ)
    (hEq:actualOldOrdinaryVariableAFAlias432 L m p*ᵥactualOldOrdinaryFineGraphJoin432 L X a+
      actualOldOrdinaryVariableAGAlias432 L m p*ᵥactualOldOrdinaryCoarseEmptyJoin432 Y b=
      actualOldOrdinaryVariableAGAlias432 L m p*ᵥ z):
    a=(fun r=>actualOldOrdinaryVariableAliasT432 L m p r.1*actualOldOrdinarySpinPlusRead432 z r.2) ∧ b=0:=by
  let t:=actualOldOrdinaryVariableAliasT432 L m p
  let XX:=actualOldOrdinaryAliasGraphDiag432 X
  let U:=actualOldOrdinaryAliasGraphUp432 t
  let D:=actualOldOrdinaryAliasGraphDown432 t
  let f:=actualOldOrdinarySpinPlusRead432 z
  have hGc:Xc=D*XX*U:=hGraph.trans (actualOldOrdinaryAliasGraphCompression432 X t).symm
  have hf:a-(U*Y)*ᵥ b=U*ᵥ f:=by
    funext r
    have h:=congrFun hEq (.inl (actualOldOrdinaryActualFinePlusIndex432 L r.1 r.2))
    rw [actualOldOrdinaryActualAugmentedFinePlus432 L m p X Y a b,
      actualOldOrdinaryAliasAGFinePlusRead432] at h
    change a r-((U*Y)*ᵥ b) r=(U*ᵥ f) r
    rw [←Matrix.mulVec_mulVec,actualOldOrdinaryAliasGraphUpRead432,actualOldOrdinaryAliasGraphUpRead432]
    exact h
  have hg:(D*XX)*ᵥ a+b=Xc*ᵥ f:=by
    funext i
    have h:=congrFun hEq (.inr (actualOldOrdinaryActualCoarseMinusIndex432 i))
    rw [actualOldOrdinaryActualAugmentedCoarseMinus432 L m p X Y a b,
      actualOldOrdinaryAliasAGCoarseMinusRead432,hz] at h
    change ((D*XX)*ᵥ a) i+b i=(Xc*ᵥ f) i
    rw [←Matrix.mulVec_mulVec,actualOldOrdinaryAliasGraphDownRead432]
    dsimp only [XX]
    simp_rw [actualOldOrdinaryAliasGraphDiagRead432]
    exact h
  have h1:(a-U*ᵥ f)-(U*Y)*ᵥ b=0:=by
    calc
      _=(a-(U*Y)*ᵥ b)-U*ᵥ f:=by abel
      _=0:=by rw [hf,sub_self]
  have h2:(D*XX)*ᵥ (a-U*ᵥ f)+b=0:=by
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,←hGc]
    calc
      _=((D*XX)*ᵥ a+b)-Xc*ᵥ f:=by abel
      _=0:=by rw [hg,sub_self]
  have hh:=actualOldOrdinaryAugmentedGraphVectorKernel432 XX U D Xc Y hGc hUnit (a-U*ᵥ f) b h1 h2
  refine ⟨?_,hh.2⟩
  rw [sub_eq_zero.mp hh.1]
  funext r
  exact actualOldOrdinaryAliasGraphUpRead432 t f r.1 r.2
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryAliasHoleGraphSolve432
