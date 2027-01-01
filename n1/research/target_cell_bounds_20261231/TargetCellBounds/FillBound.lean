import TargetCellBounds.FillPure

/-! On the canonical torus, the normalized bound is independent of the number of cells. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
  {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ}

variable {k : ℕ} {p : Fin k → Cell H} {b : Fin k → ℝ} {C E : ℝ}
  {N : (Index → X) → ℂ} {D s : ℂ} {tag : X → Cell H}


theorem filled_word [Finite X] (h : Fills p b C E tag N D s)
    (hp : PositivePairs H (hasTag tag) ρ (fun a => N a / D))
    (ha : Tiling H (hasTag tag) a) (ht : ∀ i, tag (a (rep i)) = i)
    (hc : 0 ≤ C) (hr : 1 ≤ E*C) (hb : ∀ i, 0 ≤ b i) :
    ‖N a / D‖ ≤ (E*C)^(occupied p).card * ∏ i, b i := by
  rw [← tagged_price ht]
  apply finite_chessboard hp.reflects _ _ (h.pure hc hb) ha
  · exact fun x => local_nonneg (zero_le_one.trans hr) hb (tag x)
  · intro μ x
    have e : tag (ρ μ x) = tag x := hp.kinds μ (tag x) x rfl
    exact congrArg (localCost (E*C) p b) e

theorem uniform_word [Finite X] (h : Fills p b C E tag N D s)
    (hp : PositivePairs H (hasTag tag) ρ (fun a => N a / D))
    (ha : Tiling H (hasTag tag) a) (ht : ∀ i, tag (a (rep i)) = i)
    (hc : 0 ≤ C) (hr : 1 ≤ E*C) (hb : ∀ i, 0 ≤ b i) :
    ‖N a / D‖ ≤ (E*C)^k * ∏ i, b i :=
  (filled_word h hp ha ht hc hr hb).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hr (count_cells p)) (Finset.prod_nonneg fun i _ => hb i))

end
end TargetReconstruction.Cells
