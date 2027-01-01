import TargetWardExponential.Crossing
import TargetWardExponential.Chain

/-! The marked derivative of an arbitrary product, with its full sign on the intermediate spectator subword. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
theorem signed_right (F G : Table J) {i : J} {s a : Finset J}
    (u : i ∉ s) (g : a ⊆ s) :
    shuffle p {i} s * (shuffle p a (insert i s \ a) * F a * G (insert i s \ a)) =
    shuffle p a (s \ a) * signed p i F a * mark p i G (s \ a) := by
  have q : i ∉ a := fun w => u (g w)
  have t : i ∉ s \ a := fun w => u (mem_sdiff.mp w).1
  have r := right_union p {i} (disjoint_sdiff (s:=a) (t:=s))
  rw [union_sdiff_of_subset g] at r
  rw [insert_sdiff_of_notMem s q,mark,signed,r,← crossing_single p q,
    insert_eq i (s \ a),right_union p a (disjoint_singleton_left.mpr t)]
  ring

theorem marked_product (F G : Table J) {i : J} {s : Finset J} (u : i ∉ s) :
    mark p i (conv p F G) s =
      conv p (mark p i F) G s + conv p (signed p i F) (mark p i G) s := by
  rw [mark,conv,sum_powerset_insert u,mul_add,add_comm,mul_sum,mul_sum,conv,conv]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ h => split_left p F G u (mem_powerset.mp h))
    (sum_congr rfl fun _ h => signed_right p F G u (mem_powerset.mp h))

def along (i : J) (A F : Table J) : Table J := conv p A (mark p i F)

theorem along_product (F G : Table J) {i : J} {s : Finset J}
    (u : i ∉ s) {A : Table J} (a : Matches p i A) :
    along p i A (conv p F G) s =
      conv p (along p i A F) G s + conv p F (along p i A G) s := by
  have r : Agree s (mark p i (conv p F G))
      (conv p (mark p i F) G + conv p (signed p i F) (mark p i G)) :=
    fun _ w => marked_product p F G (fun t => u (w t))
  unfold along
  rw [right_agree p A r,conv_add,Pi.add_apply,← conv_assoc,← conv_assoc p A (signed p i F),
    shift_across p F a,conv_assoc p F A]

end
end TargetWardExponential

#print axioms TargetWardExponential.signed_right
#print axioms TargetWardExponential.marked_product
#print axioms TargetWardExponential.along
#print axioms TargetWardExponential.along_product
