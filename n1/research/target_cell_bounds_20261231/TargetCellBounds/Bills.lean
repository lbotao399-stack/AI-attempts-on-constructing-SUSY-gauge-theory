import TargetCellBounds.Torus

/-! Pay a scalar factor once per occupied cell, counting all labels in that cell with multiplicity. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {p : Fin k → I} {b : Fin k → ℝ} {R : ℝ}

def occupied (p : Fin k → I) := Finset.univ.image p

def localCost (R : ℝ) (p : Fin k → I) (b : Fin k → ℝ) (i : I) : ℝ :=
  (if i ∈ occupied p then R else 1) * ∏ j ∈ Finset.univ with p j = i, b j

omit [Fintype I] in
theorem local_nonneg (hR : 0 ≤ R) (hb : ∀ j, 0 ≤ b j) (i : I) :
    0 ≤ localCost R p b i := by
  unfold localCost
  exact mul_nonneg (by split <;> positivity) (Finset.prod_nonneg fun j _ => hb j)

theorem total_cost (R : ℝ) (p : Fin k → I) (b : Fin k → ℝ) :
    ∏ i, localCost R p b i = R^(occupied p).card * ∏ j, b j := by
  unfold localCost
  rw [Finset.prod_mul_distrib,Finset.prod_fiberwise]
  rw [Finset.prod_ite_mem _ (occupied p) (fun _ => R),Finset.univ_inter,Finset.prod_const]

omit [Fintype I] in
theorem count_cells (p : Fin k → I) : (occupied p).card ≤ k := by
  simpa only [occupied,Finset.card_univ,Fintype.card_fin] using
    (Finset.card_image_le (f := p) (s := Finset.univ))

theorem volume_free (hR : 1 ≤ R) (p : Fin k → I) (hb : ∀ j, 0 ≤ b j) :
    ∏ i, localCost R p b i ≤ R^k * ∏ j, b j := by
  rw [total_cost]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (count_cells p))
    (Finset.prod_nonneg fun j _ => hb j)

end
end TargetReconstruction.Cells
