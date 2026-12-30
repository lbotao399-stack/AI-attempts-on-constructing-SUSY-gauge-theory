import XuGap.FilledBasic

/-!
# Absolute sums under a cover

Subfamilies for the estimates need not be disjoint.
-/

noncomputable section
namespace XuGap.Filled

variable {ι J : Type} [DecidableEq ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)

include hw

theorem union_sum (s t : Finset ι) :
    ∑ i ∈ s ∪ t, w i ≤ ∑ i ∈ s, w i + ∑ i ∈ t, w i := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hw i)

theorem many_sum (s : Finset J) (t : J → Finset ι) :
    ∑ i ∈ s.biUnion t, w i ≤ ∑ j ∈ s, ∑ i ∈ t j, w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert h]
    exact (union_sum w hw _ _).trans (add_le_add le_rfl ih)

theorem cover_sum (s a b : Finset ι) (u : Finset J) (t : J → Finset ι)
    (hs : s ⊆ a ∪ b ∪ u.biUnion t) :
    ∑ i ∈ s, w i ≤ ∑ i ∈ a, w i + ∑ i ∈ b, w i + ∑ j ∈ u, ∑ i ∈ t j, w i := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hw i)).trans ?_
  exact (union_sum w hw _ _).trans (add_le_add (union_sum w hw _ _) (many_sum w hw u t))

#print axioms XuGap.Filled.union_sum
#print axioms XuGap.Filled.many_sum
#print axioms XuGap.Filled.cover_sum

end XuGap.Filled
