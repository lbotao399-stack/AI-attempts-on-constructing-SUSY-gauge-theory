import TargetGradedClusters.Support

/-! The coefficient of the product uses the permutation sign in the original label order, also for interleaved subsets. -/

namespace TargetGradedClusters
noncomputable section
open Finset
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable [Fintype J]
def splitValue (A : Finset J) (F : Table J) : Table J := fun s =>
  shuffle p (s ∩ A) (s \ A) * F (s ∩ A) * F (s \ A)

def Crosses (A s : Finset J) := (∃ i ∈ s, i ∈ A) ∧ ∃ j ∈ s, j ∉ A

omit [Fintype J] in
theorem on_one_side {F : Table J} (h : F ∅ = 1) {A s : Finset J} (q : ¬ Crosses A s) :
    splitValue p A F s = F s := by
  unfold splitValue
  by_cases e : s ⊆ A
  · rw [inter_eq_left.mpr e,sdiff_eq_empty_iff_subset.mpr e,right_empty,h,one_mul,mul_one]
  obtain ⟨j,hj,nj⟩ := not_subset.mp e
  have d : Disjoint s A := disjoint_left.mpr fun _ hi ai => q ⟨⟨_,hi,ai⟩,j,hj,nj⟩
  rw [disjoint_iff_inter_eq_empty.mp d,sdiff_eq_self_of_disjoint d,left_empty,h,one_mul,one_mul]

theorem factored (F : Table J) (A : Finset J) :
    splitValue p A F = conv p (restrictTo A F) (restrictTo Aᶜ F) := by
  funext s
  rw [conv,sum_eq_single_of_mem (s ∩ A) (mem_powerset.mpr inter_subset_left)]
  · have e : s \ (s ∩ A) = s \ A := by ext i; simp
    have u : s \ A ⊆ Aᶜ := fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2
    rw [e,splitValue,restrictTo,if_pos inter_subset_right,restrictTo,if_pos u]
  · intro t ht ne
    unfold restrictTo
    by_cases e : t ⊆ A
    · have b : ¬s \ t ⊆ Aᶜ := by
        intro l
        apply ne
        refine Subset.antisymm (subset_inter (mem_powerset.mp ht) e) ?_
        intro i hi
        obtain ⟨hs,ha⟩ := mem_inter.mp hi
        exact by_contra fun q => mem_compl.mp (l (mem_sdiff.mpr ⟨hs,q⟩)) ha
      rw [if_neg b,mul_zero]
    rw [if_neg e,mul_zero,zero_mul]

theorem mixed_zero {F : Table J} (h : F ∅ = 1) (b : Pure p F) {A s : Finset J}
    (q : Crosses A s) : connected p (splitValue p A F) s = 0 := by
  obtain ⟨⟨i,hi,ai⟩,j,hj,aj⟩ := q
  rw [factored,add_log p (unit_part h _) (unit_part h _) (pure_part p b _) (pure_part p b _),
    Pi.add_apply,off_log p F (show ¬s ⊆ A from fun r => aj (r hj)),
    off_log p F (show ¬s ⊆ Aᶜ from fun r => mem_compl.mp (r hi) ai),add_zero]

end
end TargetGradedClusters

#print axioms TargetGradedClusters.splitValue
#print axioms TargetGradedClusters.Crosses
#print axioms TargetGradedClusters.on_one_side
#print axioms TargetGradedClusters.factored
#print axioms TargetGradedClusters.mixed_zero
