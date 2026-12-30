import Mathlib

/-! A finite family dominating every complex linear reading on a set. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {V W T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable [AddCommGroup T] [Module ℂ T] {s t : Set V}

def Box (s : Set V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → V), ∀ L : V →ₗ[ℂ] ℂ, ∀ y ∈ s,
    ‖L y‖ ≤ ∑ i, ‖L (x i)‖

theorem Box.mono (ht : Box t) (hs : s ⊆ t) : Box s := by
  obtain ⟨ι,hι,x,h⟩ := ht
  exact ⟨ι,hι,x,fun L y hy => h L y (hs hy)⟩

theorem point (v : V) : Box {v} := by
  refine ⟨Unit,inferInstance,fun _ => v,?_⟩
  intro L y hy
  rw [Set.mem_singleton_iff] at hy
  simp [hy]

theorem Box.image (hs : Box s) (f : V →ₗ[ℂ] W) : Box (f '' s) := by
  obtain ⟨ι,hι,x,h⟩ := hs
  refine ⟨ι,hι,fun i => f (x i),?_⟩
  rintro L _ ⟨v,hv,rfl⟩
  exact h (L.comp f) v hv

theorem Box.union (hs : Box s) (ht : Box t) : Box (s ∪ t) := by
  obtain ⟨ι,hι,x,hx⟩ := hs
  obtain ⟨κ,hκ,y,hy⟩ := ht
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim x y,?_⟩
  intro L v hv
  rw [Fintype.sum_sum_type]
  rcases hv with h | h
  · exact (hx L v h).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  · exact (hy L v h).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _))

theorem Box.add (hs : Box s) (ht : Box t) : Box (Set.image2 (· + ·) s t) := by
  obtain ⟨ι,hι,x,hx⟩ := hs
  obtain ⟨κ,hκ,y,hy⟩ := ht
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim x y,?_⟩
  rintro L _ ⟨u,hu,v,hv,rfl⟩
  rw [Fintype.sum_sum_type, map_add]
  exact (norm_add_le _ _).trans <| add_le_add (hx L u hu) (hy L v hv)

#print axioms PositiveMass.Box
#print axioms PositiveMass.Box.mono
#print axioms PositiveMass.point
#print axioms PositiveMass.Box.image
#print axioms PositiveMass.Box.union
#print axioms PositiveMass.Box.add

end PositiveMass
end
