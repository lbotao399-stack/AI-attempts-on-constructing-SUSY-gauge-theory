import FreeEnergyChoicesLite
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Set

/-! The exact falling-factorial normalization in a finite open sector.
Every ordered distinct removal roster is the first m coordinates of
some permutation of m+r. Therefore symmetric absolute squared
amplitudes let us average equally over all rosters, with the exact
factor (m+r)!/r! rather than a particle-number estimate. -/
noncomputable section
namespace FreeChosenPermLite
open FreeEnergyChoicesLite

theorem extend_chosen {m r:ℕ}(f:Fin m→Fin(m+r))(hf:Function.Injective f):
    ∃ π:Equiv.Perm(Fin(m+r)),∀ i,π(i.castAdd r)=f i:=by
  classical
  let S:Set(Fin(m+r)):=Set.range f
  let a:Fin m≃S:=Equiv.ofInjective f hf
  have hS:Fintype.card S=m:=by simpa using (Fintype.card_congr a).symm
  have hSc:Fintype.card(Sᶜ:Set(Fin(m+r)))=r:=by
    have e:=Fintype.card_congr(Equiv.Set.sumCompl S)
    rw[Fintype.card_sum,hS,Fintype.card_fin] at e
    omega
  let b:Fin r≃(Sᶜ:Set(Fin(m+r))):=Fintype.equivOfCardEq (by simp[hSc])
  let π:Equiv.Perm(Fin(m+r)):=
    (@finSumFinEquiv m r).symm.trans((Equiv.sumCongr a b).trans(Equiv.Set.sumCompl S))
  exact⟨π,fun i=>by simp[π,a,Equiv.ofInjective]⟩

theorem chosen_card(m r:ℕ):(chosen m(m+r)).card=(m+r).descFactorial m:=by
  classical
  let e:↥(chosen m(m+r))≃(Fin m↪Fin(m+r)):=
    { toFun:=fun f=>⟨f.1,by simpa[chosen] using f.2⟩
      invFun:=fun f=>⟨f,by simpa[chosen] using f.injective⟩
      left_inv:=fun f=>rfl
      right_inv:=fun f=>rfl }
  rw[←Fintype.card_coe,Fintype.card_congr e,Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_fin]

theorem chosen_factorial(m r:ℕ):r.factorial*(chosen m(m+r)).card=(m+r).factorial:=by
  rw[chosen_card]
  simpa using (Nat.factorial_mul_descFactorial (n:=m+r)(k:=m)(by omega))

#print axioms FreeChosenPermLite.extend_chosen
#print axioms FreeChosenPermLite.chosen_card
#print axioms FreeChosenPermLite.chosen_factorial
end FreeChosenPermLite
