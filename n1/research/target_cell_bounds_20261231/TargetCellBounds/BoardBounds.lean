import TargetCellBounds.BoardPrice
import TargetCellBounds.BoardLaw

/-! Divide by the full product with a fixed positive floor on the weight. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
  {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ}

variable {F : (Index → X) → ℝ}

def relative (H : ℕ) [NeZero H] (w : X → ℝ) (F : (Index → X) → ℝ)
    (a : Index → X) : ℝ := F a / price H w a

theorem price_pos (H : ℕ) [NeZero H] {δ : ℝ} (hd : 0 < δ) (hw : ∀ x, δ ≤ w x)
    (a : Index → X) : 0 < price H w a :=
  lt_of_lt_of_le (pow_pos hd _) (price_lower H hd.le hw a)

theorem relative_bounded (L : Reflects H Ty ρ F) {B : ℝ}
    (hb : ∀ a, Tiling H Ty a → F a ≤ B) {δ : ℝ} (hd : 0 < δ) (hw : ∀ x, δ ≤ w x)
    (a : Index → X) (ha : Tiling H Ty a) :
    relative H w F a ≤ B / δ^((2*H)^4) := by
  exact div_le_div₀ ((L.nonneg a ha).trans (hb a ha)) (hb a ha)
    (pow_pos hd _) (price_lower H hd.le hw a)

end
end TargetReconstruction.Cells
