import PositiveMass.Operations

/-! Finite sums with shared parameters, finite alternatives and ordered products. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {V W T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable [AddCommGroup T] [Module ℂ T] {s t : Set V}
variable {ι α : Type} {u : Set α}

theorem finite_sum (S : Finset ι) (f : ι → α → V)
    (h : ∀ i ∈ S, Box (f i '' u)) :
    Box ((fun p => ∑ i ∈ S, f i p) '' u) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    apply (point (0 : V)).mono
    rintro _ ⟨p, _, rfl⟩
    simp
  | @insert i S hi ih =>
    refine ((h i (Finset.mem_insert_self i S)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))).mono ?_
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨_,⟨p,hp,rfl⟩,_,⟨p,hp,rfl⟩,(Finset.sum_insert (f := fun j => f j p) hi).symm⟩

theorem alternatives (S : Finset ι) (q : ι → Set V) (h : ∀ i ∈ S, Box (q i)) :
    Box {v | ∃ i ∈ S, v ∈ q i} := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    apply (point (0 : V)).mono
    simp
  | @insert i S hi ih =>
    refine ((h i (Finset.mem_insert_self i S)).union (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))).mono ?_
    rintro v ⟨j,hj,hv⟩
    rcases Finset.mem_insert.mp hj with rfl|h'
    · exact Or.inl hv
    · exact Or.inr ⟨j,h',hv⟩

theorem products {A : Type} [Ring A] [Algebra ℂ A] (f : α → A)
    (h : Box (f '' u)) (k : ℕ) :
    Box ((fun w : List α => (w.map f).prod) '' {w | w.length ≤ k ∧ ∀ a ∈ w, a ∈ u}) := by
  induction k with
  | zero =>
    apply (point (1 : A)).mono
    rintro _ ⟨w, ⟨hw,_⟩, rfl⟩
    simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)]
  | succ k ih =>
    refine ((point (1 : A)).union (h.mul ih)).mono ?_
    rintro _ ⟨_|⟨a,w⟩, ⟨hw,hmem⟩,rfl⟩
    · exact Or.inl (by simp)
    refine Or.inr ⟨_,⟨a,hmem a (by simp),rfl⟩,_,⟨w,⟨?_,?_⟩,rfl⟩,rfl⟩
    · exact Nat.le_of_succ_le_succ hw
    · exact fun p hp => hmem p (List.mem_cons_of_mem _ hp)

#print axioms PositiveMass.finite_sum
#print axioms PositiveMass.alternatives
#print axioms PositiveMass.products

end PositiveMass
end
