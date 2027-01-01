import TargetWardExponential.Twist

/-! Two marked derivatives exchange with the product of the two odd signs. The coefficient blocks exchange with precisely the same sign. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
omit [LinearOrder J] in
def factor (i j : J) : ℂ := if p i then phase p j else 1

omit [LinearOrder J] in
theorem scalar_sign (i j : J) {G : Table J} (a : Matches p j G) :
    signed p i G = factor p i j • G := by
  funext s
  by_cases q : G s = 0
  · simp [signed,q]
  simp only [signed,grade,factor,a s q,Pi.smul_apply,smul_eq_mul]

theorem exchange {i j : J} {F G : Table J} (b : Matches p i F) (c : Matches p j G) :
    conv p G F = factor p i j • conv p F G := by
  rw [← shift_across p G b,scalar_sign p i j c,conv_smul]

theorem mark_exchange {i j : J} (e : i ≠ j) {s : Finset J}
    (q : i ∉ s) (r : j ∉ s) (F : Table J) :
    factor p i j * mark p i (mark p j F) s = mark p j (mark p i F) s := by
  have h : swap p j i * swap p j i = 1 := by
    simpa [shuffle] using invert p {j} {i}
  have k : factor p i j = swap p i j * swap p j i := (pair p i j e).symm
  have w : insert i (insert j s) = insert j (insert i s) := insert_comm _ _ _
  rw [mark,mark,mark,mark,w,k,insert_eq i s,insert_eq j s,
    right_union p {j} (disjoint_singleton_left.mpr q),
    right_union p {i} (disjoint_singleton_left.mpr r)]
  simp only [shuffle,prod_singleton]
  linear_combination (swap p i j * (∏ l ∈ s, swap p i l) *
    (∏ l ∈ s, swap p j l) * F (insert j ({i} ∪ s))) * h

end
end TargetWardExponential

#print axioms TargetWardExponential.factor
#print axioms TargetWardExponential.scalar_sign
#print axioms TargetWardExponential.exchange
#print axioms TargetWardExponential.mark_exchange
