import ChargedWave.Drift

/-! Compare the two products with the same running ratio. The minimum has a common linear floor, with a ceiling only on the sum. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

def floorRate (a C : ℝ) := Real.exp (-C) * (Real.exp (-C) * a)

variable {s : ℕ → Step} {q m : ℕ} {w C a A : ℝ}

theorem floor_pos (p : 0 < a) (C : ℝ) : 0 < floorRate a C := by
  unfold floorRate
  positivity

theorem prices (v : Drift s q w C) (p : a * ((m:ℝ)+1) ≤ w)
    (r : w ≤ A * ((m:ℝ)+1)) :
    floorRate a C * ((m:ℝ)+1) ≤ weight s q Step.even ∧
    floorRate a C * ((m:ℝ)+1) ≤ weight s q Step.odd ∧
    weight s q Step.even ≤ Real.exp C * A * ((m:ℝ)+1) := by
  have c : 0 ≤ C := (abs_nonneg _).trans v.even
  have le : Real.exp (-C) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have np := (Real.exp_pos (-C)).le
  have ⟨l,h⟩ := even_bounds v
  have u := (mul_le_mul_of_nonneg_left p np).trans l
  have y : 0 ≤ weight s q Step.even := (mul_nonneg np v.wp.le).trans l
  unfold floorRate
  simp only [mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left u np).trans (mul_le_of_le_one_left y le),
    (mul_le_mul_of_nonneg_left u np).trans (odd_floor v),
    h.trans (mul_le_mul_of_nonneg_left r (Real.exp_pos _).le)⟩

theorem after_price (p : 0 < a) (C D : ℝ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → D ≤ floorRate a C * ((m:ℝ)+1) := by
  obtain ⟨m₀,h⟩ := exists_nat_gt (D / floorRate a C)
  refine ⟨m₀,fun m u => ?_⟩
  rw [mul_comm, ← div_le_iff₀ (floor_pos p _)]
  exact h.le.trans ((Nat.cast_le.mpr u).trans (le_add_of_nonneg_right zero_le_one))

end ChargedWave

#print axioms ChargedWave.floor_pos
#print axioms ChargedWave.prices
#print axioms ChargedWave.after_price
