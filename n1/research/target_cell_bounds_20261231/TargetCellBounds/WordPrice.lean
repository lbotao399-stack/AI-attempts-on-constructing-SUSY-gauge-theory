import TargetCellBounds.Bills
import TargetCellBounds.Chessboard

/-! The weights of the designated board multiply to the cost of its occupied cells and the given list of factors. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
  {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ}

variable {k : ℕ} {p : Fin k → Cell H} {b : Fin k → ℝ} {C E : ℝ}
  {N : (Index → X) → ℂ} {D s : ℂ} {tag : X → Cell H}


theorem tagged_price (ha : ∀ i, tag (a (rep i)) = i) (p : Fin k → Cell H)
    (b : Fin k → ℝ) (R : ℝ) :
    price H (fun x => localCost R p b (tag x)) a =
      R^(occupied p).card * ∏ i, b i := by
  simp only [price,ha,total_cost]

theorem tagged_le (ha : ∀ i, tag (a (rep i)) = i) (p : Fin k → Cell H)
    (hb : ∀ i, 0 ≤ b i) (hR : 1 ≤ C) :
    price H (fun x => localCost C p b (tag x)) a ≤ C^k * ∏ i, b i := by
  simpa only [price,ha] using volume_free hR p hb

end
end TargetReconstruction.Cells
