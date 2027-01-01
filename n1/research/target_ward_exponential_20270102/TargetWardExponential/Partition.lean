import TargetWardExponential.Reversal

/-! Disjoint reflected and unreflected positions give a bijection on all subsets. Both deletions and residual lists keep the original order. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {R D s t a b : Finset J} {θ : J ↪ J} {u F Z : Table J}
theorem left_selection (h : a ⊆ s) (z : Disjoint s b) :
    (a ∪ b) ∩ s = a := by
  ext i
  simp only [mem_inter,mem_union]
  exact ⟨fun v => v.1.resolve_right (disjoint_left.mp z v.2),fun v => ⟨.inl v,h v⟩⟩

theorem sum_halves (z : Disjoint s t) (f : Table J) :
    ∑ w ∈ (s ∪ t).powerset, f w =
      ∑ a ∈ s.powerset, ∑ b ∈ t.powerset, f (a ∪ b) := by
  symm
  rw [← sum_product']
  refine sum_bij' (fun x _ => x.1 ∪ x.2) (fun y _ => (y ∩ s,y ∩ t)) ?_ ?_ ?_ ?_ ?_
  · intro x h
    obtain ⟨c,d⟩ := mem_product.mp h
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp c) (mem_powerset.mp d))
  · intro y _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
  · intro x h
    obtain ⟨c,d⟩ := mem_product.mp h
    apply Prod.ext
    · exact left_selection (mem_powerset.mp c) (z.mono_right (mem_powerset.mp d))
    · simp only [union_comm x.1 x.2]
      exact left_selection (mem_powerset.mp d) (z.symm.mono_right (mem_powerset.mp c))
  · intro y h
    rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp h)]
  · exact fun _ _ => rfl

theorem sdiff_halves (z : Disjoint s t) (c : a ⊆ s) (d : b ⊆ t) :
    (s ∪ t) \ (a ∪ b) = (s \ a) ∪ (t \ b) := by
  ext i
  simp only [mem_sdiff,mem_union]
  have e : i ∈ s → i ∉ t := fun k => disjoint_left.mp z k
  have u : i ∈ a → i ∈ s := fun k => c k
  have v : i ∈ b → i ∈ t := fun k => d k
  tauto

theorem residual_sum (s : Finset J) (f : Table J) :
    ∑ a ∈ s.powerset, f a = ∑ b ∈ s.powerset, f (s \ b) := by
  symm
  refine sum_bij' (fun x _ => s \ x) (fun y _ => s \ y)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) (fun _ _ => rfl)

end
end TargetWardExponential

#print axioms TargetWardExponential.left_selection
#print axioms TargetWardExponential.sum_halves
#print axioms TargetWardExponential.sdiff_halves
#print axioms TargetWardExponential.residual_sum
