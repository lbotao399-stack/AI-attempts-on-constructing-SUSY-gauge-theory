import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CellPairs
set_option maxHeartbeats 1000000

/-!
Boundary losses are estimated in the original site basis. One
common offset is selected for the whole tensor, with no condition
on the individual weights or their dependence on the draw.
-/

variable {α β ι : Type*}

def selectedMass (s : Finset α) (w : α → ℝ) (p : α → Bool) : ℝ :=
  ∑ i ∈ s, if p i then w i else 0

theorem selected_nonneg (s : Finset α) (w : α → ℝ) (p : α → Bool)
    (hw : ∀ i ∈ s, 0 ≤ w i) : 0 ≤ selectedMass s w p := by
  refine Finset.sum_nonneg fun i hi ↦ ?_
  split
  · exact hw i hi
  · exact le_rfl

theorem mass_union (s : Finset α) (r : Finset ι) (w : α → ℝ)
    (bad : ι → α → Bool) (lost : α → Bool)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (covered : ∀ i ∈ s, lost i = true → ∃ j ∈ r, bad j i = true) :
    selectedMass s w lost ≤ ∑ j ∈ r, selectedMass s w (bad j) := by
  unfold selectedMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  have hp (j : ι) (_ : j ∈ r) : 0 ≤ if bad j i then w i else 0 := by
    split
    · exact hw i hi
    · exact le_rfl
  split
  next h =>
    obtain ⟨j, hj, hit⟩ := covered i hi h
    simpa only [hit, if_true] using Finset.single_le_sum hp hj
  next => exact Finset.sum_nonneg hp

theorem boundary_sum (s : Finset α) (u : Finset β) (w : α → ℝ)
    (edge : β → α → Bool) (hw : ∀ i ∈ s, 0 ≤ w i)
    (multiplicity : ∀ i ∈ s, (u.filter (fun j ↦ edge j i)).card ≤ 8) :
    ∑ j ∈ u, selectedMass s w (edge j) ≤ 8 * ∑ i ∈ s, w i := by
  unfold selectedMass
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast multiplicity i hi) (hw i hi)

theorem margin_choice (s : Finset α) (slots : Finset ι) (u : Finset β)
    (w : α → ℝ) (edge : β → ι → α → Bool) (lost : β → α → Bool)
    (nonempty : u.Nonempty) (size : 64 * slots.card ≤ u.card)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (covered : ∀ j ∈ u, ∀ i ∈ s, lost j i = true → ∃ k ∈ slots, edge j k i = true)
    (multiplicity : ∀ k ∈ slots, ∀ i ∈ s, (u.filter (fun j ↦ edge j k i)).card ≤ 8) :
    ∃ j ∈ u, selectedMass s w (lost j) ≤ (∑ i ∈ s, w i) / 8 := by
  have h₁ := Finset.sum_le_sum (s := u) (fun j hj ↦
    mass_union s slots w (edge j) (lost j) hw (covered j hj))
  rw [Finset.sum_comm (s := u) (t := slots)] at h₁
  have h₂ := Finset.sum_le_sum (s := slots) (fun k hk ↦
    boundary_sum s u w (fun j ↦ edge j k) hw (multiplicity k hk))
  rw [Finset.sum_const, nsmul_eq_mul] at h₂
  obtain ⟨j, hj, low⟩ := Finset.exists_min_image u (fun j ↦ selectedMass s w (lost j)) nonempty
  have h₃ := Finset.sum_le_sum (s := u) low
  rw [Finset.sum_const, nsmul_eq_mul] at h₃
  have hs : 64 * (slots.card : ℝ) ≤ (u.card : ℝ) := by exact_mod_cast size
  have hu : 0 < (u.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr nonempty
  have hs' := mul_le_mul_of_nonneg_right hs (Finset.sum_nonneg hw)
  refine ⟨j, hj, ?_⟩
  apply le_of_mul_le_mul_left _ hu
  linarith

#print axioms Overlap.CellPairs.selectedMass
#print axioms Overlap.CellPairs.selected_nonneg
#print axioms Overlap.CellPairs.mass_union
#print axioms Overlap.CellPairs.boundary_sum
#print axioms Overlap.CellPairs.margin_choice

end Overlap.CellPairs
