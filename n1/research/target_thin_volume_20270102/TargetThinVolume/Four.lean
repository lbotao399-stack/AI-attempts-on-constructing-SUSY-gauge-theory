import TargetThinVolume.Degrees

/-! All four inputs have dimension 9/2. The orders for arities one to four are 7/2, 5, 11/2 and 6. One fourth of the full charge fits at every slot. -/

namespace TargetThinVolume
noncomputable section
open Finset
open scoped BigOperators
variable {k : ℕ} {w M ρ : ℝ} {s t : Finset (Fin k)}
def fourth (s : Finset (Fin 4)) : ℝ :=
  match s.card with
  | 1 => 7/2
  | 2 => 5
  | 3 => 11/2
  | _ => 6

theorem four : ready fourth 6 := by
  refine ⟨fun _ => degree 4 6 / 4,?_,?_⟩
  · intro s
    by_cases b : s = ∅
    · simp [b,charge]
    rw [sum_const,nsmul_eq_mul,charge,if_neg b]
    have x := card_pos.mpr (nonempty_iff_ne_empty.mpr b)
    have y := card_le_univ s
    rw [Fintype.card_fin] at y
    have cases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by omega
    rcases cases with h|h|h|h <;> norm_num [fourth,degree,h]
  · rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    norm_num [degree]

end
end TargetThinVolume

#print axioms TargetThinVolume.fourth
#print axioms TargetThinVolume.four
