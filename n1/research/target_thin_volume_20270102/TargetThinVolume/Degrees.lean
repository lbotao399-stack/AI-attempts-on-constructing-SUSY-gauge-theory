import TargetThinVolume.Allocation

/-! The common exponent is the full charge from (15) with half an epsilon reserved as in (18). The last inequality is strict even for four labels. -/

namespace TargetThinVolume
noncomputable section
open Finset
open scoped BigOperators
variable {k : ℕ} {w M ρ : ℝ} {s t : Finset (Fin k)}
def degree (k : ℕ) (w : ℝ) : ℝ := w + 1 - (4 * (k : ℝ) - 1) / 200

def ready (d : Finset (Fin k) → ℝ) (w : ℝ) : Prop :=
  ∃ a : Fin k → ℝ, allocation d a ∧ ∑ i, a i = degree k w

theorem full_charge (d : Finset (Fin k) → ℝ) (h : 0 < k) (e : d univ = w) :
    charge d univ = degree k w := by
  have hn : (univ : Finset (Fin k)) ≠ ∅ := by
    intro b
    have u := congrArg Finset.card b
    simp only [card_univ,Fintype.card_fin,card_empty] at u
    omega
  rw [charge,if_neg hn,card_univ,Fintype.card_fin,e,degree]
  ring

theorem slack (h : k ≤ 4) : w + 1 - 8 / 100 < degree k w := by
  have : (k : ℝ) ≤ 4 := by exact_mod_cast h
  unfold degree
  linarith

theorem singleton (d : Finset (Fin 1) → ℝ) (e : d univ = w) : ready d w := by
  refine ⟨fun _ => degree 1 w,?_,by simp⟩
  intro s
  by_cases h : s = ∅
  · simp [h,charge]
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  have b := card_le_univ s
  have u := eq_univ_of_card s (le_antisymm b (by simpa using hp))
  rw [u,full_charge d (by decide) e]
  simp

end
end TargetThinVolume

#print axioms TargetThinVolume.degree
#print axioms TargetThinVolume.ready
#print axioms TargetThinVolume.full_charge
#print axioms TargetThinVolume.slack
#print axioms TargetThinVolume.singleton
