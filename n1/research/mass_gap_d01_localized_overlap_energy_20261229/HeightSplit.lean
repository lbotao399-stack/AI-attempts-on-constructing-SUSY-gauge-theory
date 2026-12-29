import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Occupancy arithmetic in windows.md. Each positive singular height has
a finite number of quaternionic lines. A complex determinant can use
two coordinates on such a line, a positive source uses at most one.
-/

open Finset

namespace SharpHeight

variable {ι : Type*}

/-- At one height, split the complex count without reusing a
quaternionic line in either factor. -/
def Legal (m l a : ℕ) : Prop := a ≤ m ∧ a ≤ l ∧ m - a ≤ l

/-- Split a roster with surplus at most one on the first side. -/
theorem half_up (s : Finset ι) (m l : ι → ℕ)
    (cap : ∀ i ∈ s, m i ≤ 2 * l i) :
    ∃ u : ι → ℕ, (∀ i ∈ s, Legal (m i) (l i) (u i)) ∧
        (∑ i ∈ s, u i) = ((∑ i ∈ s, m i) + 1) / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨m, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨v, h, hsum⟩ := ih (fun i hi => cap i (mem_insert_of_mem hi))
    let r := ((m a + (∑ i ∈ s, m i)) + 1) / 2 - ∑ i ∈ s, v i
    let u := fun i => if i = a then r else v i
    refine ⟨u, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with hia | his
      · subst i
        have hc := cap a (mem_insert_self _ _)
        simp only [u, if_pos rfl, Legal, r]
        omega
      · have hne : i ≠ a := by rintro rfl; exact ha his
        simpa only [u, if_neg hne] using h i his
    · have agree : ∑ i ∈ s, u i = ∑ i ∈ s, v i := by
        refine sum_congr rfl fun i hi => ?_
        have hne : i ≠ a := by rintro rfl; exact ha hi
        simp [u, hne]
      rw [sum_insert ha, sum_insert ha, agree]
      simp only [u, if_pos rfl, r]
      omega

/-- The complementary side of a legal split is legal. -/
theorem flip {m l a : ℕ} (h : Legal m l a) : Legal m l (m - a) := by
  unfold Legal at *
  omega

theorem complement_sum (s : Finset ι) (m l u : ι → ℕ)
    (hu : ∀ i ∈ s, Legal (m i) (l i) (u i)) :
    (∑ i ∈ s, u i) + (∑ i ∈ s, (m i - u i)) = ∑ i ∈ s, m i := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i hi => Nat.add_sub_of_le (hu i hi).1

/-- Split the selected and unselected rosters separately. The selected
side rounds up even when the total number of pairs is even. -/
theorem selected_split (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (m l : ι → ℕ) (cap : ∀ i ∈ s, m i ≤ 2 * l i) :
    ∃ u : ι → ℕ, (∀ i ∈ s, Legal (m i) (l i) (u i)) ∧
      (∑ i ∈ s, u i) = ((∑ i ∈ s, m i) + 1) / 2 ∧
      (∑ i ∈ s.filter p, u i) = ((∑ i ∈ s.filter p, m i) + 1) / 2 ∧
      (∑ i ∈ s.filter p, (m i - u i)) = (∑ i ∈ s.filter p, m i) / 2 := by
  let t := s.filter p
  let r := s.filter fun i => ¬ p i
  obtain ⟨v, hv, vcount⟩ := half_up t m l (fun i hi => cap i (mem_filter.mp hi).1)
  obtain ⟨w, hw, wcount⟩ := half_up r m l (fun i hi => cap i (mem_filter.mp hi).1)
  let a := ∑ i ∈ t, m i
  let u := fun i => if p i then v i else if a % 2 = 0 then w i else m i - w i
  have hlegal : ∀ i ∈ s, Legal (m i) (l i) (u i) := by
    intro i hi
    by_cases hp : p i
    · simpa only [u, if_pos hp] using hv i (mem_filter.mpr ⟨hi, hp⟩)
    · have h := hw i (mem_filter.mpr ⟨hi, hp⟩)
      simp only [u, if_neg hp]
      split
      · exact h
      · exact flip h
  have htag : (∑ i ∈ t, u i) = (a + 1) / 2 := by
    refine (sum_congr rfl ?_).trans vcount
    intro i hi
    simp only [u, if_pos (mem_filter.mp hi).2]
  have tag_sum := complement_sum t m l u (fun i hi => hlegal i (mem_filter.mp hi).1)
  refine ⟨u, hlegal, ?_, htag, ?_⟩
  · have cut (f : ι → ℕ) :
        (∑ i ∈ s, f i) = (∑ i ∈ t, f i) + (∑ i ∈ r, f i) :=
      (sum_filter_add_sum_filter_not s p f).symm
    rw [cut u, cut m, htag]
    have wr : (∑ i ∈ r, u i) =
        if a % 2 = 0 then (∑ i ∈ r, w i) else (∑ i ∈ r, (m i - w i)) := by
      split
      · rename_i z
        exact sum_congr rfl fun i hi => by simp [u, (mem_filter.mp hi).2, z]
      · rename_i z
        exact sum_congr rfl fun i hi => by simp [u, (mem_filter.mp hi).2, z]
    have wtot := complement_sum r m l w hw
    rw [wr]
    change _ = (a + _ + 1) / 2
    split <;> omega
  · change (∑ i ∈ t, (m i - u i)) = a / 2
    change _ + _ = a at tag_sum
    omega

#print axioms SharpHeight.half_up
#print axioms SharpHeight.flip
#print axioms SharpHeight.complement_sum
#print axioms SharpHeight.selected_split

end SharpHeight
