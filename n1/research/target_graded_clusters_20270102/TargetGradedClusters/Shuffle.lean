import Mathlib

/-! A marked set is read in its original order. Every exchanged pair of odd labels contributes one minus sign. The order is an order of labels, never an order of spacetime points. -/

namespace TargetGradedClusters
noncomputable section
open Finset
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
def phase (i : J) : ℂ := if p i then -1 else 1

def parity (s : Finset J) := ∏ i ∈ s, phase p i

def swap (i j : J) : ℂ := if j < i ∧ p i then phase p j else 1

def shuffle (s t : Finset J) := ∏ i ∈ s, ∏ j ∈ t, swap p i j

theorem right_empty (s : Finset J) : shuffle p s ∅ = 1 := by simp [shuffle]

theorem left_empty (s : Finset J) : shuffle p ∅ s = 1 := by simp [shuffle]

theorem left_union {s t : Finset J} (l : Disjoint s t) (u : Finset J) :
    shuffle p (s ∪ t) u = shuffle p s u * shuffle p t u := prod_union l

theorem right_union (u : Finset J) {s t : Finset J} (l : Disjoint s t) :
    shuffle p u (s ∪ t) = shuffle p u s * shuffle p u t := by
  simp only [shuffle,prod_union l,prod_mul_distrib]

theorem shuffle_abs (s t : Finset J) : ‖shuffle p s t‖ = 1 := by
  have a (i j : J) : ‖swap p i j‖ = 1 := by simp [swap,phase,apply_ite norm]
  simp [shuffle,norm_prod,a]

theorem invert (s t : Finset J) : shuffle p s t * shuffle p s t = 1 := by
  have a (i j : J) : swap p i j * swap p i j = 1 := by
    unfold swap phase
    split <;> simp_all
  simp only [shuffle,← prod_mul_distrib,a,prod_const_one]

theorem pair (i j : J) (e : i ≠ j) :
    swap p i j * swap p j i = if p i then phase p j else 1 := by
  rcases lt_or_gt_of_ne e with l|l <;> cases b : p i <;> cases c : p j <;>
    simp [swap,phase,l,l.not_gt,b,c]

theorem even_commutes {s t : Finset J} (d : Disjoint s t)
    (b : parity p t = 1) : shuffle p s t = shuffle p t s := by
  have m : shuffle p s t * shuffle p t s = 1 := by
    unfold shuffle
    conv_lhs => rhs;rw [prod_comm]
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro i hi
    rw [← prod_mul_distrib]
    calc
      _ = ∏ j ∈ t, if p i then phase p j else 1 :=
        prod_congr rfl fun j hj => pair p i j (disjoint_iff_ne.mp d i hi j hj)
      _ = 1 := by cases a : p i <;> simp [parity] at b ⊢; exact b
  calc
    _ = shuffle p s t * (shuffle p t s * shuffle p t s) := by rw [invert,mul_one]
    _ = _ := by rw [← mul_assoc,m,one_mul]

end
end TargetGradedClusters

#print axioms TargetGradedClusters.phase
#print axioms TargetGradedClusters.parity
#print axioms TargetGradedClusters.swap
#print axioms TargetGradedClusters.shuffle
#print axioms TargetGradedClusters.right_empty
#print axioms TargetGradedClusters.left_empty
#print axioms TargetGradedClusters.left_union
#print axioms TargetGradedClusters.right_union
#print axioms TargetGradedClusters.shuffle_abs
#print axioms TargetGradedClusters.invert
#print axioms TargetGradedClusters.pair
#print axioms TargetGradedClusters.even_commutes
