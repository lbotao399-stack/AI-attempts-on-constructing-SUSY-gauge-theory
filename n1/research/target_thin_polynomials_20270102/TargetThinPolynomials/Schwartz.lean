import TargetThinPolynomials.Lift

/-! A period-independent Schwartz estimate before summing the two parities. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
variable {N : ℕ+} {d : ℝ}
def sizeFive (f : Test) : ℝ :=
  2 ^ 5 * (Finset.Iic (5, 0)).sup (schwartzSeminormFamily ℂ Space ℂ) f

theorem sizeFive_nonneg (f : Test) : 0 ≤ sizeFive f := by
  unfold sizeFive
  exact mul_nonneg (by norm_num) (apply_nonneg _ _)

def cell (d : ℝ) (f : Test) (j : Lattice N × Point4) :=
  (d/N)^4 * ‖f (grid d j)‖

theorem cell_nonneg (d : ℝ) (f : Test) (j : Lattice N × Point4) :
    0 ≤ cell d f j := by unfold cell; positivity

theorem cell_le (hd : 0 < d) (f : Test) (j : Lattice N × Point4) :
    cell d f j ≤ coverWeight (d/N) (rad (liftedSite j)) * sizeFive f := by
  have h : (1 + ‖grid d j‖)^5 * ‖f (grid d j)‖ ≤ sizeFive f := by
    unfold sizeFive
    simpa using! SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
      (m := (5, 0)) (k := 5) (n := 0) le_rfl le_rfl f (grid d j)
  rw [cell, coverWeight, div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [le_div_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (rad_le_grid hd j) 1) 5)
    (norm_nonneg _)).trans h

theorem sum_cell (hd : 0 < d) (f : Test) (s : Finset (Lattice N × Point4)) :
    ∑ j ∈ s, cell d f j ≤ ((d/N)^4 + 80) * sizeFive f := by
  refine (Finset.sum_le_sum (fun j (_ : j ∈ s) => cell_le hd f j)).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sizeFive_nonneg f)
  have h := on_subset (show 0 < d / N by positivity) (s.image liftedSite)
  rw [Finset.sum_image liftedSite_injective.injOn] at h
  exact h

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.sizeFive
#print axioms TargetThinPolynomials.sizeFive_nonneg
#print axioms TargetThinPolynomials.cell
#print axioms TargetThinPolynomials.cell_nonneg
#print axioms TargetThinPolynomials.cell_le
#print axioms TargetThinPolynomials.sum_cell
