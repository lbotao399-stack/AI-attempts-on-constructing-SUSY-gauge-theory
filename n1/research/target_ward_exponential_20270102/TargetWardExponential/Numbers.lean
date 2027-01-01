import TargetWardExponential.Bracket

/-! The second identity in (17) on subwords, followed by the complete Ward number for the original bracket. The sign at the equation band is not dropped. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {L M S : Finset J} {A B : J → Table J} {b c u Z : Table J}
theorem bracket_number (h : Disjoint L M) (q : Disjoint L S) (r : Disjoint M S)
    (a : Marked p L A) (d : Marked p M B)
    (e : Agree (M ∪ S) (act p L A u) b) (f : Agree (L ∪ S) (act p M B u) c) :
    Agree S (bracket p L A M B u) (act p L A c - act p M B b) := by
  intro s t
  rw [← commutator_eq p u h (q.mono_right t) (r.mono_right t) a d,
    commutator,Pi.sub_apply,Pi.sub_apply,act_agree p (A:=A) f s t,
    act_agree p (A:=B) e s t]

theorem differentiate_row (a : Marked p L A) (q : Disjoint L S)
    (v : Ward p M (L ∪ S) B c Z) (w : Ward p L S A b Z) :
    act p L A (act p M B Z) S =
      conv p (act p L A c) Z S + conv p (conv p c b) Z S := by
  rw [act_agree p (A:=A) v S (Subset.refl S),act_product p c Z a q,
    right_agree p c w,conv_assoc p c b]

omit [LinearOrder J] in
theorem smaller {F G : Table J} (e : Agree S F G) {s : Finset J} (h : s ⊆ S) :
    Agree s F G := fun _ q => e _ (q.trans h)

theorem bracket_old (h : Disjoint L M) (q : Disjoint L S) (r : Disjoint M S)
    (a : Marked p L A) (d : Marked p M B) (t : Pure p b)
    (v : Ward p L (M ∪ S) A b Z) (w : Ward p M (L ∪ S) B c Z) :
    Agree S (bracket p L A M B Z) (conv p (act p L A c - act p M B b) Z) := by
  intro s l
  rw [← commutator_eq p Z h (q.mono_right l) (r.mono_right l) a d,
    commutator,Pi.sub_apply,differentiate_row p a (q.mono_right l)
      (smaller w (union_subset_union (Subset.refl L) l)) (smaller v (l.trans subset_union_right)),
    differentiate_row p d (r.mono_right l) (smaller v (union_subset_union (Subset.refl M) l))
      (smaller w (l.trans subset_union_right)),conv_swap p c b t,add_sub_add_right_eq_sub,
    sub_conv,Pi.sub_apply]

end
end TargetWardExponential

#print axioms TargetWardExponential.bracket_number
#print axioms TargetWardExponential.differentiate_row
#print axioms TargetWardExponential.smaller
#print axioms TargetWardExponential.bracket_old
