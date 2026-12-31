import TargetCellBounds.Torus

/-! Attach one nonnegative test weight to each cell of a board. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
  {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ}

def price (H : ℕ) [NeZero H] (w : X → ℝ) (a : Index → X) : ℝ :=
  ∏ p : Cell H, w (a (rep p))

theorem price_nonneg (H : ℕ) [NeZero H] (hw : ∀ x, 0 ≤ w x) (a : Index → X) :
    0 ≤ price H w a :=
  Finset.prod_nonneg fun _ _ => hw _

theorem price_lower (H : ℕ) [NeZero H] {δ : ℝ} (hd : 0 ≤ δ)
    (hw : ∀ x, δ ≤ w x) (a : Index → X) : δ^((2*H)^4) ≤ price H w a := by
  have he := Finset.prod_le_prod (s := Finset.univ) (fun _ _ => hd)
    (fun p _ => hw (a (rep (p : Cell H))))
  simpa only [Finset.prod_const,Finset.card_univ,cells_card,price] using he

theorem pure_price (H : ℕ) [NeZero H] {r : ℝ} (hw : ∀ n, w (a n) = r) :
    price H w a = r^((2*H)^4) := by
  simp only [price,hw,Finset.prod_const,Finset.card_univ,cells_card]

end
end TargetReconstruction.Cells
