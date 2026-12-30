import SelectedSector.HaarPlane

/-! Vacuum energy §2 (5). Use a fresh coordinate chart at each
axis. Each intermediate scalar is shared by its two readings. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000


def fourTurns (β u : ℝ) (a p : ℂ) : Prop :=
  ∃ (P : Fin 4 → HaarPlane) (z : Fin 5 → ℂ), z 0 = a ∧ z 4 = p ∧
    ∀ j, (P j).before β u j = z j.castSucc ∧ (P j).after β u j = z j.succ

theorem four_turns {β u : ℝ} {a p : ℂ} (hb : 0 ≤ β) (hu : 0 ≤ u) (h : fourTurns β u a p) :
    ‖p‖ ≤ a.re := by
  obtain ⟨P,z,rfl,rfl,he⟩ := h
  have step (j : Fin 4) : ‖z j.succ‖ ≤ (z j.castSucc).re := by
    rw [← (he j).1,← (he j).2]
    exact (P j).bound hb hu j
  have one (j : Fin 4) : ‖z j.succ‖ ≤ ‖z j.castSucc‖ :=
    (step j).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  exact (one 3).trans ((one 2).trans ((one 1).trans (step 0)))

theorem four_turns_compensated {β u w : ℝ} {a p : ℂ}
    (hb : 0 ≤ β) (hu : 0 ≤ u) (h : fourTurns β u a p) :
    ‖(Real.exp (-w):ℂ) * p‖ ≤ ((Real.exp (-w):ℂ) * a).re := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (four_turns hb hu h) (Real.exp_pos _).le

#print axioms XuGap.SelectedSector.fourTurns
#print axioms XuGap.SelectedSector.four_turns
#print axioms XuGap.SelectedSector.four_turns_compensated
end XuGap.SelectedSector
