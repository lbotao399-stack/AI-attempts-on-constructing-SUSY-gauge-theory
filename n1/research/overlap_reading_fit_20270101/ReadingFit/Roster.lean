import ReadingFit.Down

/-! The curvature test and the profile multi-index remain fixed under each descent. The omitted top reading is the one with undifferentiated profile. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

def curvature (r : List ℕ) := (r.map fun n => 4 + 2*n).sum

def total (r : List ℕ) (α : Multi) (l : Word) :=
  curvature r + weight l + 2 * mass α

def retain (full : Bool) (d : ℕ) (r : List ℕ) (α : Multi) (l : Word) : Prop :=
  (r ≠ [] ∨ l ≠ []) ∧ total r α l ≤ d ∧
  (full = true ∨ α ≠ 0 ∨ total r α l < d)

theorem lower_closed (b : Bool) (d : ℕ) (r : List ℕ) (α : Multi) :
    Down (retain b d r α) := by
  rintro l ⟨v,u,-⟩ j k m
  have lt : total r α j < d := by unfold total at *; omega
  refine ⟨?_,lt.le,Or.inr (Or.inr lt)⟩
  rcases v with v|v
  · exact Or.inl v
  · exact Or.inr fun e => v (List.length_eq_zero_iff.mp (by rw [← k,e]; rfl))

theorem before_top {l : Word} {r : List ℕ} (a : r ≠ [] ∨ l ≠ []) :
    ∀ j : Word, j.length = l.length → weight j < weight l →
      retain false (curvature r + weight l) r 0 j := by
  intro j k m
  have t : retain true (curvature r + weight l) r 0 l :=
    ⟨a, by simp [total,mass_zero], Or.inl rfl⟩
  obtain ⟨v,-⟩ := lower_closed _ _ _ _ l t j k m
  exact ⟨v,by simp [total,mass_zero,m.le],Or.inr (Or.inr (by simp [total,mass_zero,m]))⟩

end ReadingFit

#print axioms ReadingFit.lower_closed
#print axioms ReadingFit.before_top
