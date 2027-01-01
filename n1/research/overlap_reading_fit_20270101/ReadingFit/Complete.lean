import ReadingFit.Flat

/-! The bare exact-weight columns are normalized for every Taylor table with the same origin. This verifies the fit assumptions on the unrestricted spinor coordinate model. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable {P : Symbol} (h : AtOrigin P)
include h

theorem flat_lower (d : ℕ) (v : DataAt d) (α : Multi) (l : Word) (u : weight l < d) :
    tensor P (flatColumn d v α) l = 0 := by
  have b : Before weight d (flatColumn d v α) := by
    intro j k
    rw [flat_at,dif_neg k.ne]
  exact h.all_slots.maps b l u

theorem flat_valid (d : ℕ) : Fixed (flat P h).read flatColumn d := by
  apply normalized_iff.mp
  constructor
  · intro x
    funext l
    change tensor P (flatColumn d x 0) l.val = x l
    have b : Before weight (weight l.val) (flatColumn d x 0) := by
      intro j k
      rw [flat_at,dif_neg (k.trans_eq l.property).ne]
    rw [h.all_slots _ _ b,flat_at,dif_pos l.property,if_pos rfl]
  · intro x
    funext i l
    exact flat_lower h d x _ l.val (l.property.trans_lt (reduced i))

theorem flat_turn (d : ℕ) : (flat P h).intertwines flatColumn d := by
  intro v
  funext α l
  change rho (flatColumn d v α) l = flatColumn d (spinFlat d v) α l
  rw [rho_at,flat_at,flat_at]
  by_cases e : weight l=d <;> by_cases a : α=0 <;> simp [e,a,spinFlat]

theorem flat_ok (b : Bool) (d : ℕ) :
    OnMenu (flat P h).read flatColumn b d ∧ (flat P h).allowed flatColumn b d :=
  ⟨fun _ => flat_valid h _,fun _ => flat_turn h _⟩

end ReadingFit

#print axioms ReadingFit.flat_lower
#print axioms ReadingFit.flat_valid
#print axioms ReadingFit.flat_turn
#print axioms ReadingFit.flat_ok
