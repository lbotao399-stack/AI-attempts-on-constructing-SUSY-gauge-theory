import TargetWardExponential.Symmetry
import TargetWardExponential.Action

/-! Lie bracket on distinct marked occurrences. Coefficients of the inner variation are differentiated as source functions before any restriction to constants. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {L M S : Finset J} {A B : J → Table J} {b c u Z : Table J}
def commutator (L : Finset J) (A : J → Table J) (M : Finset J)
    (B : J → Table J) (F : Table J) :=
  act p L A (act p M B F) - act p M B (act p L A F)

def bracket (L : Finset J) (A : J → Table J) (M : Finset J)
    (B : J → Table J) (F : Table J) :=
  act p M (fun j => act p L A (B j)) F - act p L (fun i => act p M B (A i)) F

theorem expand_twice (Z : Table J) (a : Marked p L A) (q : Disjoint L S)
    (M : Finset J) (B : J → Table J) :
    act p L A (act p M B Z) S =
      act p M (fun j => act p L A (B j)) Z S + second p L A M B Z S := by
  unfold act
  rw [show (∑ i ∈ L, along p i (A i) (∑ j ∈ M, along p j (B j) Z)) =
    (∑ j ∈ M, act p L A (along p j (B j) Z)) from act_sum p L A M _]
  rw [second,Finset.sum_apply,Finset.sum_apply,Finset.sum_apply,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  exact act_product p (B i) (mark p i Z) a q

theorem commutator_eq (F : Table J) (h : Disjoint L M) (q : Disjoint L S)
    (r : Disjoint M S) (a : Marked p L A) (b : Marked p M B) :
    commutator p L A M B F S = bracket p L A M B F S := by
  rw [commutator,Pi.sub_apply,expand_twice p F a q,expand_twice p F b r,
    second_symm p F h q r a b,add_sub_add_right_eq_sub,bracket,Pi.sub_apply]

end
end TargetWardExponential

#print axioms TargetWardExponential.commutator
#print axioms TargetWardExponential.bracket
#print axioms TargetWardExponential.expand_twice
#print axioms TargetWardExponential.commutator_eq
