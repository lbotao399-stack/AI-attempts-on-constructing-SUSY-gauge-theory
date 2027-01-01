import ActualOldOrdinaryAliasReflection432
/-! Actual odd centered box is exactly even at complex momentum.
Thus reflected -p,-l alias transfer is the same h_L(q)^m,
not a conjugated complex-momentum evaluation. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryCenteredBoxEven432(L:ℕ)(hodd:L%2=1)(p:HistMomentum):
    histBox L (-p)=histBox L p:=by
  have hC:L=2*((L-1)/2)+1:=by omega
  unfold histBox
  apply Finset.prod_congr rfl;intro i _
  congr 1
  rw [←Equiv.sum_comp (Fin.revPerm (n:=L))]
  apply Finset.sum_congr rfl;intro j _
  have hj:((j.rev.val:ℤ)-(((L-1)/2:ℕ):ℤ))=
       -((j.val:ℤ)-(((L-1)/2:ℕ):ℤ)):=by rw [Fin.val_rev];omega
  have hjc:((j.rev.val:ℂ)-(((L-1)/2:ℕ):ℂ))=
       -((j.val:ℂ)-(((L-1)/2:ℕ):ℂ)):=by exact_mod_cast hj
  simp only [Fin.revPerm_apply,Pi.neg_apply]
  rw [hjc]
  congr 1
  ring

theorem actualOldOrdinaryAliasBoxReflection432(L:ℕ)(hL:0<L)(hodd:L%2=1)
    (p:HistMomentum)(l:HistAlias L):
    histBox L (histAliasMomentum L (-p) (actualOldOrdinaryAliasReflect432 L l))=
      histBox L (histAliasMomentum L p l):=by
  rw [show histAliasMomentum L (-p) (actualOldOrdinaryAliasReflect432 L l)=
    -histAliasMomentum L p l from funext (actualOldOrdinaryAliasReflectMomentum432 L hL hodd p l)]
  exact actualOldOrdinaryCenteredBoxEven432 L hodd _
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryCenteredBoxEven432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasBoxReflection432
