import TargetCellBounds.BoardBounds
import TargetCellBounds.PriceSymmetry
import TargetCellBounds.NormSplit

/-! Apply the periodic tiling inequality to the actual ratio of function and cell weights. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
  {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ}

variable {F : (Index → X) → ℝ}

theorem positive_weight (L : Reflects H Ty ρ F) {B : ℝ} (hb : ∀ a, Tiling H Ty a → F a ≤ B)
    {δ : ℝ} (hd : 0 < δ) (hw : ∀ x, δ ≤ w x) (hr : ∀ μ x, w (ρ μ x) = w x)
    (hp : PureEstimate H Ty F w) (ha : Tiling H Ty a) : F a ≤ price H w a := by
  have h : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr (NeZero.ne H)
  have ht : relative H w F a ≤ 1 := by
    refine tiling_le_one h L.kinds ?_ (relative_bounded L hb hd hw) ?_ ?_ ?_ ha
    · exact fun b h' => div_nonneg (L.nonneg b h') (price_pos H hd hw b).le
    · intro b h' q
      rw [relative,L.shift b h' q,price_shift h',relative]
    · intro b h' μ
      exact normalized_square (price_square h' hr μ) (L.square b h' μ)
    · intro b h' ht
      exact (div_le_one (price_pos H hd hw b)).mpr (hp b h' ht)
  exact (div_le_one (price_pos H hd hw a)).mp ht

end
end TargetReconstruction.Cells
