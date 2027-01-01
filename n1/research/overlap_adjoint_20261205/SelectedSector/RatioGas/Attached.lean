import PrimitiveRatios.Actual

/-! A finite subset is attached to the prescribed sites if each component meets them. Deleting a marked hit leaves all other components attached to the enlarged roots. -/
namespace XuGap.RatioGas
noncomputable section
open scoped BigOperators

open scoped Classical
variable {I T : Type} [DecidableEq T] (A : I → Finset T) (S : Finset T) (z : T)
    {u v K : Finset I} {i : I}

def attached (A : I → Finset T) (S : Finset T) (v : Finset I) : Prop :=
  ∀ P : I → Prop, (∀ i ∈ v, ¬Disjoint (A i) S → P i) →
    (∀ i ∈ v, ∀ j ∈ v, ¬Disjoint (A i) (A j) → P i → P j) →
    ∀ i ∈ v, P i

omit [DecidableEq T] in
theorem none : attached A ∅ v ↔ v = ∅ := by
  constructor
  · intro h
    exact Finset.eq_empty_of_forall_notMem
      (h (fun _ => False) (by simp) (by simp))
  rintro rfl
  simp [attached]

omit [DecidableEq T] in
theorem initial (h : attached A S v) (p : v.Nonempty) :
    ∃ i ∈ v, ¬Disjoint (A i) S := by
  obtain ⟨j,hj⟩ := p
  exact h (fun _ => ∃ i ∈ v, ¬Disjoint (A i) S)
    (fun i hi g => ⟨i,hi,g⟩) (fun _ _ _ _ _ g => g) j hj

theorem shrink (h : attached A (insert z S) v) (p : ∀ i ∈ v, z ∉ A i) :
    attached A S v := by
  intro P start step
  refine h P ?_ step
  intro i hi d
  apply start i hi
  obtain ⟨j,r,t⟩ := Finset.not_disjoint_iff.mp d
  rcases Finset.mem_insert.mp t with rfl|t
  · exact False.elim ((p _ hi) r)
  exact Finset.not_disjoint_iff.mpr ⟨_,r,t⟩

theorem erase [DecidableEq I] (h : attached A (insert z S) v) (g : z ∈ A i) :
    attached A (S ∪ A i) (v.erase i) := by
  intro P start step k hk
  have a : ∀ j ∈ v, j = i ∨ P j := by
    apply h
    · intro j hj d
      by_cases e : j = i
      · exact Or.inl e
      right
      apply start j (Finset.mem_erase.mpr ⟨e,hj⟩)
      exact fun r => d (Disjoint.mono_right (Finset.insert_subset
        (Finset.mem_union_right _ g) Finset.subset_union_left) r)
    intro j hj l hl d p
    by_cases e : l = i
    · exact Or.inl e
    right
    have r := Finset.mem_erase.mpr ⟨e,hl⟩
    by_cases t : j = i
    · subst j
      exact start l r fun b => d (Disjoint.mono_right Finset.subset_union_right b).symm
    exact step j (Finset.mem_erase.mpr ⟨t,hj⟩) l r d (p.resolve_left t)
  exact (a k (Finset.mem_erase.mp hk).2).resolve_left (Finset.mem_erase.mp hk).1

end
end XuGap.RatioGas
#print axioms XuGap.RatioGas.attached
#print axioms XuGap.RatioGas.none
#print axioms XuGap.RatioGas.initial
#print axioms XuGap.RatioGas.shrink
#print axioms XuGap.RatioGas.erase
