import TargetCellBounds.BoardPositive
import TargetCellBounds.PriceLimit
import TargetCellBounds.BoardFinite

/-! A weighted chessboard inequality for arbitrary even side, with no positivity assumption on individual weights beyond nonnegativity. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
  {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ}

variable {F : (Index → X) → ℝ}

theorem weighted_chessboard (L : Reflects H Ty ρ F)
    {B : ℝ} (hb : ∀ a, Tiling H Ty a → F a ≤ B)
    (hw : ∀ x, 0 ≤ w x) (hr : ∀ μ x, w (ρ μ x) = w x)
    (hp : PureEstimate H Ty F w) (ha : Tiling H Ty a) :
    F a ≤ price H w a := by
  apply price_limit
  intro ε he
  exact positive_weight L hb he (fun x => le_add_of_nonneg_left (hw x))
    (fun μ x => congrArg (· + ε) (hr μ x)) (pure_larger hp hw he.le) ha

theorem finite_chessboard [Finite X] (L : Reflects H Ty ρ F)
    (hw : ∀ x, 0 ≤ w x) (hr : ∀ μ x, w (ρ μ x) = w x)
    (hp : PureEstimate H Ty F w) (ha : Tiling H Ty a) :
    F a ≤ price H w a := by
  obtain ⟨_,hb⟩ := board_bound H Ty F
  exact weighted_chessboard L hb hw hr hp ha

end
end TargetReconstruction.Cells
