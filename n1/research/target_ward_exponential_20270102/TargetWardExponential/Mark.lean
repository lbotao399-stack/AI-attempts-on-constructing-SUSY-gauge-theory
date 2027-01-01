import TargetWardExponential.Algebra

/-! Left insertion at a fresh label. The shuffle sign moves it through every earlier odd occurrence. Values on words containing the reserved label are never used. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
def mark (i : J) (F : Table J) : Table J := fun s =>
  shuffle p {i} s * F (insert i s)

theorem left_sign {i : J} {a b : Finset J} (v : i ∉ a) (w : Disjoint a b) :
    shuffle p {i} (a ∪ b) * shuffle p (insert i a) b =
      shuffle p a b * shuffle p {i} a := by
  rw [right_union p _ w,insert_eq,left_union p (disjoint_singleton_left.mpr v)]
  calc
    _ = shuffle p a b * shuffle p {i} a * (shuffle p {i} b * shuffle p {i} b) := by ring
    _ = _ := by rw [invert,mul_one]

theorem right_sign {i : J} {a b : Finset J} (v : i ∉ a) (t : i ∉ b)
    (w : Disjoint a b) (e : parity p a = 1) :
    shuffle p {i} (a ∪ b) * shuffle p a (insert i b) =
      shuffle p a b * shuffle p {i} b := by
  rw [right_union p _ w,insert_eq,right_union p _ (disjoint_singleton_left.mpr t),
    even_commutes p (disjoint_singleton_left.mpr v) e]
  calc
    _ = shuffle p a b * shuffle p {i} b * (shuffle p a {i} * shuffle p a {i}) := by ring
    _ = _ := by rw [invert,mul_one]

theorem split_left (F G : Table J) {i : J} {s a : Finset J} (u : i ∉ s) (g : a ⊆ s) :
    shuffle p {i} s *
      (shuffle p (insert i a) (insert i s \ insert i a) *
        F (insert i a) * G (insert i s \ insert i a)) =
    shuffle p a (s \ a) * mark p i F a * G (s \ a) := by
  have q : i ∉ a := fun h => u (g h)
  have f : insert i s \ insert i a = s \ a := by
    ext j
    by_cases e : j = i
    · simp [e,u]
    simp [e]
  have e := left_sign p q (disjoint_sdiff (t:=s))
  rw [union_sdiff_of_subset g] at e
  rw [f,mark,← mul_assoc,← mul_assoc,e]
  ring

end
end TargetWardExponential

#print axioms TargetWardExponential.mark
#print axioms TargetWardExponential.left_sign
#print axioms TargetWardExponential.right_sign
#print axioms TargetWardExponential.split_left
