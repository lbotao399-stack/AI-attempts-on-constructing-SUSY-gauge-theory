import XuGap.WardGramMoment

/-!
# A finite measurable first-hit partition with boundary ties retained
-/

noncomputable section
open Set
namespace XuGap.WardAdaptive

variable {X : Type*} (s : ℕ → Set X)

def firstHit (j : ℕ) := s j \ ⋃ i ∈ Finset.range j, s i

theorem firstHit_iff (j : ℕ) (x : X) :
    x ∈ firstHit s j ↔ x ∈ s j ∧ ∀ i < j, x ∉ s i := by
  simp [firstHit]

theorem firstHit_measurable [MeasurableSpace X] (h : ∀ i, MeasurableSet (s i)) (j : ℕ) :
    MeasurableSet (firstHit s j) :=
  (h j).diff (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => h i)

theorem firstHit_prev {j : ℕ} {x : X} (h : x ∈ firstHit s j) :
    j = 0 ∨ x ∉ s (j-1) := by
  rcases Nat.eq_zero_or_pos j with he | he
  · exact .inl he
  exact .inr (((firstHit_iff s j x).mp h).2 _ (by omega))

theorem firstHit_unique {i j : ℕ} {x : X} (hi : x ∈ firstHit s i) (hj : x ∈ firstHit s j) :
    i = j := by
  rw [firstHit_iff] at hi hj
  exact le_antisymm (le_of_not_gt fun h => hi.2 j h hj.1) (le_of_not_gt fun h => hj.2 i h hi.1)

theorem firstHit_found {J : ℕ} {x : X} (h : x ∈ s J) :
    ∃ j : Fin (J+1), x ∈ firstHit s j.val := by
  classical
  have hex : ∃ j, x ∈ s j := ⟨J,h⟩
  refine ⟨⟨Nat.find hex,Nat.lt_succ_of_le (Nat.find_min' hex h)⟩,?_⟩
  rw [firstHit_iff]
  exact ⟨Nat.find_spec hex,fun _ hl => Nat.find_min hex hl⟩

#print axioms XuGap.WardAdaptive.firstHit
#print axioms XuGap.WardAdaptive.firstHit_iff
#print axioms XuGap.WardAdaptive.firstHit_measurable
#print axioms XuGap.WardAdaptive.firstHit_prev
#print axioms XuGap.WardAdaptive.firstHit_unique
#print axioms XuGap.WardAdaptive.firstHit_found

end XuGap.WardAdaptive
