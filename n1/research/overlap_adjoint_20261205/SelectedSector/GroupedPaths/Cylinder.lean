import Mathlib.Tactic

/-! A finite family of ordered path assignments. An acceptor is forced by earlier sends. Its coordinate may vary freely in the covering rectangle. The rectangles remain disjoint. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators

variable {n : ℕ} {T : Fin n → Type} (skip : ∀ i, T i)
    (send : ∀ i, T i → Option (Fin n))

def forced (d : ∀ i, T i) : Prop :=
  ∀ i, d i = skip i ↔ ∃ j < i, send j (d j) = some i

def covers (d x : ∀ i, T i) : Prop :=
  ∀ i, d i = skip i ∨ d i = x i

theorem forced_unique {d e x : ∀ i, T i} (hd : forced skip send d)
    (he : forced skip send e) (hx : covers skip d x) (hy : covers skip e x) : d = e := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have equivalence : d i = skip i ↔ e i = skip i := by
      rw [hd i, he i]
      constructor
      · rintro ⟨j, hj, h⟩
        exact ⟨j, hj, by rwa [← ih j hj]⟩
      · rintro ⟨j, hj, h⟩
        exact ⟨j, hj, by rwa [ih j hj]⟩
    by_cases h : d i = skip i
    · exact h.trans (equivalence.mp h).symm
    · exact ((hx i).resolve_left h).trans ((hy i).resolve_left (mt equivalence.mpr h)).symm

open Classical in
def rectangle (d : ∀ i, T i) (E : ∀ i, Finset (T i)) (i : Fin n) : Finset (T i) :=
  if d i = skip i then E i else {d i}

theorem rectangle_subset {d : ∀ i, T i} {E : ∀ i, Finset (T i)}
    (hd : d ∈ Fintype.piFinset E) :
    Fintype.piFinset (rectangle skip d E) ⊆ Fintype.piFinset E := by
  classical
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro i
  have h := Fintype.mem_piFinset.mp hx i
  unfold rectangle at h
  split at h
  · exact h
  · rw [Finset.mem_singleton.mp h]
    exact Fintype.mem_piFinset.mp hd i

theorem rectangle_covers {d x : ∀ i, T i} {E : ∀ i, Finset (T i)}
    (hx : x ∈ Fintype.piFinset (rectangle skip d E)) : covers skip d x := by
  classical
  intro i
  have h := Fintype.mem_piFinset.mp hx i
  unfold rectangle at h
  split at h
  · exact Or.inl (by assumption)
  · exact Or.inr (Finset.mem_singleton.mp h).symm

theorem rectangle_bound (s : Finset (∀ i, T i)) (E : ∀ i, Finset (T i))
    (f : ∀ i, T i → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (hs : s ⊆ Fintype.piFinset E) (valid : ∀ d ∈ s, forced skip send d) :
    (∑ d ∈ s, ∏ i, ∑ x ∈ rectangle skip d E i, f i x) ≤ ∏ i, ∑ x ∈ E i, f i x := by
  classical
  have disj : (s : Set (∀ i, T i)).PairwiseDisjoint
      (fun d => Fintype.piFinset (rectangle skip d E)) := by
    intro d hd e he hde
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact hde (forced_unique skip send (valid d hd) (valid e he)
      (rectangle_covers skip hx) (rectangle_covers skip hy))
  have sub : (s.biUnion (fun d => Fintype.piFinset (rectangle skip d E))) ⊆
      Fintype.piFinset E := by
    intro x hx
    obtain ⟨d, hd, h⟩ := Finset.mem_biUnion.mp hx
    exact rectangle_subset skip (hs hd) h
  simp_rw [Finset.prod_univ_sum]
  rw [← Finset.sum_biUnion disj]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => Finset.prod_nonneg fun i _ => hf i _)

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.forced
#print axioms XuGap.GroupedPaths.covers
#print axioms XuGap.GroupedPaths.forced_unique
#print axioms XuGap.GroupedPaths.rectangle
#print axioms XuGap.GroupedPaths.rectangle_subset
#print axioms XuGap.GroupedPaths.rectangle_covers
#print axioms XuGap.GroupedPaths.rectangle_bound
