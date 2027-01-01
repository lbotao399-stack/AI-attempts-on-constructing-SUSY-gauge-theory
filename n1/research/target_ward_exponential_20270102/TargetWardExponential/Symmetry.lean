import TargetWardExponential.Exchange
import TargetWardExponential.Direction

/-! Mixed second derivatives cancel with the field coefficients held fixed. The field coefficients themselves will be differentiated in the next step. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
def second (L : Finset J) (A : J → Table J) (M : Finset J)
    (B : J → Table J) (F : Table J) :=
  ∑ j ∈ M, conv p (B j) (act p L A (mark p j F))

theorem twice (F : Table J) {i j : J} {s : Finset J}
    {A B : Table J} (e : i ≠ j) (q : i ∉ s) (r : j ∉ s)
    (a : Matches p i A) (b : Matches p j B) :
    conv p B (along p i A (mark p j F)) s =
      conv p A (along p j B (mark p i F)) s := by
  rw [along,along,← conv_assoc,← conv_assoc,exchange p a b,
    smul_conv,← conv_smul]
  apply right_agree
  intro t w
  exact mark_exchange p e (fun h => q (w h)) (fun h => r (w h)) F

theorem second_symm (F : Table J) {L M S : Finset J} {A B : J → Table J}
    (h : Disjoint L M) (q : Disjoint L S) (r : Disjoint M S)
    (a : Marked p L A) (b : Marked p M B) :
    second p L A M B F S = second p M B L A F S := by
  simp only [second,act,sum_right,Finset.sum_apply]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  exact twice p F (disjoint_iff_ne.mp h _ hi _ hj) (disjoint_left.mp q hi)
    (disjoint_left.mp r hj) (a i hi) (b j hj)

end
end TargetWardExponential

#print axioms TargetWardExponential.second
#print axioms TargetWardExponential.twice
#print axioms TargetWardExponential.second_symm
