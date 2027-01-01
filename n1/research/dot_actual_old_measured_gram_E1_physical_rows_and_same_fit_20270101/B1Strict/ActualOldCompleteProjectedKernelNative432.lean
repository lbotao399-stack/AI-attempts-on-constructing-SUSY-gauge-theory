import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card

/-! Complete downward-closed projected reading list:
the triangular leading identity is the literal mathematical
fact of original charge-equivariance Lemma2(a),(b).
No single projected reading commutation. -/
noncomputable section
open scoped BigOperators
namespace WeightTurn

def actualOldCompleteProjectedReading432 (n:ℕ)
    (L:Fin n→Fin n→ℂ)(x:Fin n→ℂ)(i:Fin n):ℂ:=
  x i+∑j:Fin n, if j.val<i.val then L i j*x j else 0

theorem actualOldCompleteProjectedZero432 (n:ℕ)
    (L:Fin n→Fin n→ℂ)(x:Fin n→ℂ)
    (h:∀i,actualOldCompleteProjectedReading432 n L x i=0):
    x=0:=by
  have hz:∀m:ℕ,∀i:Fin n,i.val=m→x i=0:=by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i hi
      have hs: (∑j:Fin n, if j.val<i.val then L i j*x j else 0)=0:=by
        apply Finset.sum_eq_zero
        intro j _
        split
        · next hj =>
          rw [ih j.val (hi ▸ hj) j rfl,mul_zero]
        · rfl
      have hh:=h i
      rw [actualOldCompleteProjectedReading432,hs,add_zero] at hh
      exact hh
  funext i
  exact hz i.val i rfl

theorem actualOldCompleteProjectedKernel432 {A:Type*}
    (n:ℕ)(L:Fin n→Fin n→ℂ)(bare:A→Fin n→ℂ)
    (Q:A→A)(T:(Fin n→ℂ)→(Fin n→ℂ))
    (hT:T 0=0)(hInter:∀a,bare (Q a)=T (bare a))
    (a:A)(h:∀i,actualOldCompleteProjectedReading432 n L (bare a) i=0):
    ∀i,actualOldCompleteProjectedReading432 n L (bare (Q a)) i=0:=by
  have e:=actualOldCompleteProjectedZero432 n L (bare a) h
  rw [hInter,e,hT]
  intro i
  simp [actualOldCompleteProjectedReading432]

end WeightTurn
#print axioms WeightTurn.actualOldCompleteProjectedZero432
#print axioms WeightTurn.actualOldCompleteProjectedKernel432
