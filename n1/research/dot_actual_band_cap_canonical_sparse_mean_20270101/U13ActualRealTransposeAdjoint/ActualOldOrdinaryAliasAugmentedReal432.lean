import ActualOldOrdinaryVariableSpinReal432
import ActualOldOrdinaryVariableAugmentedMaps432
/-! True real-momentum alias compression columns. Actual t is real
by same odd centered box and real alias momentum. Thus the
reflected-transpose alias rows used in original Gram are their
Hermitian adjoints only on this real slice. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators ComplexConjugate
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryAliasTransferReal432(L m:ℕ)(hodd:L%2=1)
    (p:HistMomentum)(hp:∀i,conj (p i)=p i)(l:HistAlias L):
    conj (actualOldOrdinaryVariableAliasT432 L m p l)=actualOldOrdinaryVariableAliasT432 L m p l:=by
  unfold actualOldOrdinaryVariableAliasT432
  rw [map_mul,map_inv₀,Complex.conj_ofReal,map_pow,
    actualOldOrdinaryHistBoxReal432 L hodd _ (actualOldOrdinaryAliasMomentumReal432 L p l hp)]

theorem actualOldOrdinaryAliasAugmentedReal432(L m:ℕ)(hodd:L%2=1)
    (p:HistMomentum)(hp:∀i,conj (p i)=p i):
    (actualOldOrdinaryVariableAFAlias432 L m p)ᵀ=(actualOldOrdinaryVariableAFAlias432 L m p)ᴴ ∧
    (actualOldOrdinaryVariableAGAlias432 L m p)ᵀ=(actualOldOrdinaryVariableAGAlias432 L m p)ᴴ:=by
  have ht:∀l,conj (actualOldOrdinaryVariableAliasT432 L m p l)=actualOldOrdinaryVariableAliasT432 L m p l:=
    actualOldOrdinaryAliasTransferReal432 L m hodd p hp
  constructor
  · ext a b
    cases b with
    | inl f=>
      change (if f.val=a then (1:ℂ) else 0)=conj (if f.val=a then (1:ℂ) else 0)
      split_ifs <;> simp
    | inr g=>
      change (if g.val=a.2 then actualOldOrdinaryVariableAliasT432 L m p a.1 else 0)=
        conj (if g.val=a.2 then actualOldOrdinaryVariableAliasT432 L m p a.1 else 0)
      split_ifs <;> simp [ht]
  · ext a b
    cases b with
    | inl f=>
      change (if f.val.2=a then actualOldOrdinaryVariableAliasT432 L m p f.val.1 else 0)=
        conj (if f.val.2=a then actualOldOrdinaryVariableAliasT432 L m p f.val.1 else 0)
      split_ifs <;> simp [ht]
    | inr g=>
      change (if g.val=a then (1:ℂ) else 0)=conj (if g.val=a then (1:ℂ) else 0)
      split_ifs <;> simp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryAliasTransferReal432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryAliasAugmentedReal432
