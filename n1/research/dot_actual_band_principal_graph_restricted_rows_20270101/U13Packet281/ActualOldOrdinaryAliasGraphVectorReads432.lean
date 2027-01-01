import ActualOldOrdinaryAliasGraphCompression432
/-! Exact vector reads for literal alias block graph and scalar
spin-blind up/down transfer t on actual common finite alias roster. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix
open scoped BigOperators Matrix
set_option maxHeartbeats 1000000
variable {A:Type*}[Fintype A][DecidableEq A]

theorem actualOldOrdinaryAliasGraphUpRead432(t:A→ℂ)(b:Fin 2→ℂ)(l:A)(i:Fin 2):
    (actualOldOrdinaryAliasGraphUp432 t *ᵥ b) (l,i)=t l*b i:=by
  unfold Matrix.mulVec dotProduct actualOldOrdinaryAliasGraphUp432
  change (∑j:Fin 2,(if i=j then t l else 0)*b j)=_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj;simp [Ne.symm hj]
  · simp

theorem actualOldOrdinaryAliasGraphDownRead432(t:A→ℂ)(a:A×Fin 2→ℂ)(i:Fin 2):
    (actualOldOrdinaryAliasGraphDown432 t *ᵥ a) i=∑l:A,t l*a (l,i):=by
  unfold Matrix.mulVec dotProduct actualOldOrdinaryAliasGraphDown432
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro l _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj;simp [Ne.symm hj]
  · simp

theorem actualOldOrdinaryAliasGraphDiagRead432(X:A→Matrix (Fin 2) (Fin 2) ℂ)(a:A×Fin 2→ℂ)(l:A)(i:Fin 2):
    (actualOldOrdinaryAliasGraphDiag432 X *ᵥ a) (l,i)=(X l *ᵥ (fun j=>a (l,j))) i:=by
  unfold Matrix.mulVec dotProduct actualOldOrdinaryAliasGraphDiag432
  rw [Fintype.sum_prod_type,Finset.sum_eq_single l]
  · simp
  · intro k _ hk;simp [Ne.symm hk]
  · simp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasGraphUpRead432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasGraphDownRead432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasGraphDiagRead432
