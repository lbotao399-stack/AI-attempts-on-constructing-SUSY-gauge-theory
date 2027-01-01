import ActualOldOrdinaryVariableAugmentedMaps432
import ActualOldOrdinaryAliasGraphCompression432
import ActualOldOrdinaryPaperProjectionGraphRange432
/-! Actual reconstructed original variable AF/AG alias matrices,
on literal occupied graph u=(a_l,X_l a_l) and empty coarse
w=(-Yc b,b). Every actual compressed fine-plus and coarse-minus
read has the original normal form. Missing old SameXBank byte
source remains explicit; this is the exact printed formulas. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinaryFineGraphJoin432(L:ℕ)(X:HistAlias L→Matrix (Fin 2) (Fin 2) ℂ)
    (a:HistAlias L×Fin 2→ℂ):ActualOldOrdinaryFineSpin432 L→ℂ:=
  fun r=>actualOldOrdinarySpinJoin432 (fun i=>a (r.1,i)) (X r.1 *ᵥ (fun i=>a (r.1,i))) r.2

def actualOldOrdinaryCoarseEmptyJoin432(Y:Matrix (Fin 2) (Fin 2) ℂ)(b:Fin 2→ℂ):Fin 4→ℂ:=
  actualOldOrdinarySpinJoin432 (-(Y *ᵥ b)) b

def actualOldOrdinaryActualFinePlusIndex432(L:ℕ)(l:HistAlias L)(i:Fin 2):ActualOldOrdinaryFinePlus432 L:=
  ⟨(l,actualOldOrdinaryPlusSpin432 i),by exact i.isLt⟩

def actualOldOrdinaryActualCoarseMinusIndex432(i:Fin 2):ActualOldOrdinaryCoarseMinus432:=
  ⟨actualOldOrdinaryMinusSpin432 i,by
    change (2:ℕ) ≤ i.val + 2
    omega⟩

theorem actualOldOrdinaryFineGraphJoinPlus432(L:ℕ)(X:HistAlias L→Matrix (Fin 2) (Fin 2) ℂ)
    (a:HistAlias L×Fin 2→ℂ)(l:HistAlias L)(i:Fin 2):
    actualOldOrdinaryFineGraphJoin432 L X a (l,actualOldOrdinaryPlusSpin432 i)=a (l,i):=by
  change actualOldOrdinarySpinPlusRead432
    (actualOldOrdinarySpinJoin432 (fun i=>a (l,i)) (X l *ᵥ (fun i=>a (l,i)))) i=_
  rw [actualOldOrdinarySpinJoinPlus432]

theorem actualOldOrdinaryFineGraphJoinMinus432(L:ℕ)(X:HistAlias L→Matrix (Fin 2) (Fin 2) ℂ)
    (a:HistAlias L×Fin 2→ℂ)(l:HistAlias L)(i:Fin 2):
    actualOldOrdinaryFineGraphJoin432 L X a (l,actualOldOrdinaryMinusSpin432 i)=
      (X l *ᵥ (fun k=>a (l,k))) i:=by
  change actualOldOrdinarySpinMinusRead432
    (actualOldOrdinarySpinJoin432 (fun i=>a (l,i)) (X l *ᵥ (fun i=>a (l,i)))) i=_
  rw [actualOldOrdinarySpinJoinMinus432]

theorem actualOldOrdinaryActualAugmentedFinePlus432(L m:ℕ)(p:HistMomentum)
    (X:HistAlias L→Matrix (Fin 2) (Fin 2) ℂ)(Y:Matrix (Fin 2) (Fin 2) ℂ)
    (a:HistAlias L×Fin 2→ℂ)(b:Fin 2→ℂ)(l:HistAlias L)(i:Fin 2):
    ((actualOldOrdinaryVariableAFAlias432 L m p *ᵥ actualOldOrdinaryFineGraphJoin432 L X a)+
      (actualOldOrdinaryVariableAGAlias432 L m p *ᵥ actualOldOrdinaryCoarseEmptyJoin432 Y b))
      (.inl (actualOldOrdinaryActualFinePlusIndex432 L l i))=
      a (l,i)-actualOldOrdinaryVariableAliasT432 L m p l*(Y *ᵥ b) i:=by
  let s:=actualOldOrdinaryPlusSpin432 i
  have hf: (∑k:ActualOldOrdinaryFineSpin432 L,(if (l,s)=k then (1:ℂ) else 0)*
      actualOldOrdinaryFineGraphJoin432 L X a k)=a (l,i):=by
    rw [Finset.sum_eq_single (l,s)]
    · simp [s,actualOldOrdinaryFineGraphJoinPlus432]
    · intro k _ hk;simp [Ne.symm hk]
    · simp
  have hg:(∑j:Fin 4,(if s=j then actualOldOrdinaryVariableAliasT432 L m p l else 0)*
      actualOldOrdinaryCoarseEmptyJoin432 Y b j)=
      -(actualOldOrdinaryVariableAliasT432 L m p l*(Y *ᵥ b) i):=by
    rw [Finset.sum_eq_single s]
    · simp only [if_pos rfl,actualOldOrdinaryCoarseEmptyJoin432,s]
      change actualOldOrdinaryVariableAliasT432 L m p l*
        (actualOldOrdinarySpinPlusRead432 (actualOldOrdinarySpinJoin432 (-(Y *ᵥ b)) b) i)=_
      rw [actualOldOrdinarySpinJoinPlus432];simp
    · intro j _ hj;simp [Ne.symm hj]
    · simp
  change (∑k:ActualOldOrdinaryFineSpin432 L,(if (l,s)=k then (1:ℂ) else 0)*
      actualOldOrdinaryFineGraphJoin432 L X a k)+
    (∑j:Fin 4,(if s=j then actualOldOrdinaryVariableAliasT432 L m p l else 0)*
      actualOldOrdinaryCoarseEmptyJoin432 Y b j)=_
  rw [hf,hg]
  ring

theorem actualOldOrdinaryActualAugmentedCoarseMinus432(L m:ℕ)(p:HistMomentum)
    (X:HistAlias L→Matrix (Fin 2) (Fin 2) ℂ)(Y:Matrix (Fin 2) (Fin 2) ℂ)
    (a:HistAlias L×Fin 2→ℂ)(b:Fin 2→ℂ)(i:Fin 2):
    ((actualOldOrdinaryVariableAFAlias432 L m p *ᵥ actualOldOrdinaryFineGraphJoin432 L X a)+
      (actualOldOrdinaryVariableAGAlias432 L m p *ᵥ actualOldOrdinaryCoarseEmptyJoin432 Y b))
      (.inr (actualOldOrdinaryActualCoarseMinusIndex432 i))=
      (∑l:HistAlias L,actualOldOrdinaryVariableAliasT432 L m p l*(X l *ᵥ (fun j=>a (l,j))) i)+b i:=by
  let s:=actualOldOrdinaryMinusSpin432 i
  change (∑k:ActualOldOrdinaryFineSpin432 L,(if s=k.2 then actualOldOrdinaryVariableAliasT432 L m p k.1 else 0)*
      actualOldOrdinaryFineGraphJoin432 L X a k)+
    (∑j:Fin 4,(if s=j then (1:ℂ) else 0)*actualOldOrdinaryCoarseEmptyJoin432 Y b j)=_
  rw [Fintype.sum_prod_type]
  have hF:∀l:HistAlias L,(∑j:Fin 4,(if s=j then actualOldOrdinaryVariableAliasT432 L m p l else 0)*
    actualOldOrdinaryFineGraphJoin432 L X a (l,j))=
      actualOldOrdinaryVariableAliasT432 L m p l*(X l *ᵥ (fun j=>a (l,j))) i:=by
    intro l
    rw [Finset.sum_eq_single s]
    · simp [s,actualOldOrdinaryFineGraphJoinMinus432]
    · intro j _ hj;simp [Ne.symm hj]
    · simp
  simp_rw [hF]
  congr 1
  rw [Finset.sum_eq_single s]
  · simp only [if_pos rfl,if_true,one_mul,actualOldOrdinaryCoarseEmptyJoin432,s]
    change actualOldOrdinarySpinMinusRead432 (actualOldOrdinarySpinJoin432 (-(Y *ᵥ b)) b) i=_
    rw [actualOldOrdinarySpinJoinMinus432]
  · intro j _ hj;simp [Ne.symm hj]
  · simp
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryActualAugmentedFinePlus432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryActualAugmentedCoarseMinus432
