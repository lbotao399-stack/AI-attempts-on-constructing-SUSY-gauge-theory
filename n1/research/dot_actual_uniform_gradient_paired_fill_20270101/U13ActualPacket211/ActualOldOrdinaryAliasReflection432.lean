import ActualOldOrdinaryAliasInverseSumPrice432
/-! Exact opposite fine Fourier phase under actual centered odd alias
reflection. Useful for particle end after physical reflected-transpose
readback, not arbitrary identification of particle and hole. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinaryAliasReflect432(L:ℕ):HistAlias L≃HistAlias L where
  toFun l:=fun i=>(l i).rev
  invFun l:=fun i=>(l i).rev
  left_inv l:=by funext i;simp
  right_inv l:=by funext i;simp

theorem actualOldOrdinaryAliasReflectOffset432(L:ℕ)(hodd:L%2=1)(l:HistAlias L)(i:Fin 4):
    actualHistAliasOffset432 L (actualOldOrdinaryAliasReflect432 L l) i=
      -actualHistAliasOffset432 L l i:=by
  have hC:L=2*((L-1)/2)+1:=by omega
  unfold actualHistAliasOffset432
  change ((l i).rev.val:ℤ)-(((L-1)/2:ℕ):ℤ)=_
  rw [Fin.val_rev]
  omega

theorem actualOldOrdinaryAliasReflectMomentum432(L:ℕ)(hL:0<L)(hodd:L%2=1)(p:HistMomentum)
    (l:HistAlias L)(i:Fin 4):
    histAliasMomentum L (-p) (actualOldOrdinaryAliasReflect432 L l) i=
      -histAliasMomentum L p l i:=by
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  apply (mul_right_cancel₀ hLc)
  rw [actualOldAliasScaledMomentumExact432 L hL (-p) _ i,neg_mul,
    actualOldAliasScaledMomentumExact432 L hL p l i,
    actualOldOrdinaryAliasReflectOffset432 L hodd l i]
  push_cast
  simp only [Pi.neg_apply]
  ring

theorem actualOldOrdinaryAliasInverseOppositePhase432(L:ℕ)(hL:0<L)(hodd:L%2=1)
    (p:HistMomentum)(F:HistAlias L→ℂ)(r:HistAlias L):
    (∑l:HistAlias L,Complex.exp (-Complex.I*(∑i:Fin 4,histAliasMomentum L p l i*
      (actualHistAliasOffset432 L r i:ℂ)))*F l)/(L:ℂ)^2=
      actualOldOrdinaryAliasInverse432 L (-p) (fun l=>F (actualOldOrdinaryAliasReflect432 L l)) r:=by
  unfold actualOldOrdinaryAliasInverse432
  congr 1
  rw [←Equiv.sum_comp (actualOldOrdinaryAliasReflect432 L)]
  apply Finset.sum_congr rfl;intro l _
  unfold actualOldOrdinaryFineAliasPhase432
  have hQ(i:Fin 4):histAliasMomentum L p (actualOldOrdinaryAliasReflect432 L l) i=
      -histAliasMomentum L (-p) l i:=by
    simpa using actualOldOrdinaryAliasReflectMomentum432 L hL hodd (-p) l i
  simp only [hQ,neg_mul,Finset.sum_neg_distrib,mul_neg,neg_neg]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasReflectOffset432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasReflectMomentum432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasInverseOppositePhase432
