import TargetThinQuotient.Profiles

/-! Sum the thin-profile comparisons in the actual seminormed target. Null columns and small perturbations may differ from cell to cell. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology
variable {I B E : Type} [Fintype I] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [SeminormedAddCommGroup E] [NormedSpace ℂ E] {v : I → B} {K δ κ : ℝ}
theorem cells {J : Type} [Fintype J] (c : cost v K) (k : 0 ≤ K)
    (p : 0 ≤ κ) (d : 0 ≤ δ) (s : K * δ ≤ 1/2)
    (T : J → B →L[ℂ] E) (z : J → E) {P D : ℝ}
    (h : ∀ j i, ∃ e, ‖e‖ ≤ δ ∧ ‖T j (v i + e)‖ ≤ κ)
    (b : ∀ j, ∃ y, ‖y‖ ≤ P * D ∧ ‖z j - T j y‖ ≤ κ * D) :
    ‖∑ j, z j‖ ≤ (Fintype.card J : ℝ) * ((1 + 2 * K * P) * κ * D) := by
  calc
    _ ≤ ∑ _j : J, (1 + 2 * K * P) * κ * D :=
      norm_sum_le_of_le _ fun j _ => profile c (T j) k p d s (h j) (b j)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end
end TargetThinQuotient

#print axioms TargetThinQuotient.cells
