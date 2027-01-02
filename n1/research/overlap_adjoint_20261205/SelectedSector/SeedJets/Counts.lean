import SeedJets.Variation

/-! Incidence is additive over distinct constructors, decreases on restriction, and multiplies by the number of retained channel labels. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open SeedBudget
variable {Y I J : Type} [Fintype I] [Fintype J] {k j : ℕ}

theorem both {a : I ⊕ J → Finset Y}
    (h : slots Finset.univ (fun i => a (.inl i)) k)
    (g : slots Finset.univ (fun i => a (.inr i)) j) :
    slots Finset.univ a (k+j) := by
  classical
  intro x
  have e : Finset.univ.filter (fun i => x ∈ a i) =
      (Finset.univ.filter (fun i => x ∈ a (.inl i))).disjSum
        (Finset.univ.filter (fun i => x ∈ a (.inr i))) := by
    ext i
    cases i <;> simp
  rw [e,Finset.card_disjSum]
  exact Nat.add_le_add (h x) (g x)

theorem subslots {a : I → Finset Y} (h : slots Finset.univ a k)
    (f : J → I) (hf : Function.Injective f) : slots Finset.univ (fun i => a (f i)) k := by
  classical
  intro x
  refine le_trans ?_ (h x)
  apply Finset.card_le_card_of_injOn f _ hf.injOn
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩

theorem channels {a : I × J → Finset Y}
    (h : ∀ i, slots Finset.univ (fun j => a (i,j)) k) :
    slots Finset.univ a (Fintype.card I*k) := by
  classical
  intro x
  let f := fun i : I => (Finset.univ.filter (fun j => x ∈ a (i,j))).image (Prod.mk i)
  have inc : Finset.univ.filter (fun i => x ∈ a i) ⊆ Finset.univ.biUnion f := by
    rintro ⟨i,j⟩ hij
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hij).2⟩,rfl⟩⟩
  refine (Finset.card_le_card inc).trans (Finset.card_biUnion_le.trans ?_)
  have he : ∑ _ : I, k = Fintype.card I*k := by simp
  rw [← he]
  exact Finset.sum_le_sum fun i _ => Finset.card_image_le.trans (h i x)

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.both
#print axioms XuGap.SeedJets.subslots
#print axioms XuGap.SeedJets.channels
