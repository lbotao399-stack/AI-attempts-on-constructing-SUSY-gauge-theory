import TargetThinVolume.Double

/-! Apply the existing chessboard theorem separately to the polynomial and vacuum types. No positivity of individual polynomial coefficients is imposed. -/

namespace TargetThinVolume
noncomputable section
open TargetReconstruction.Cells TargetReconstruction.Cells.Board
open scoped BigOperators
variable {H : ℕ} [NeZero H] {X : Type} {tag : X → Bool}
  {turn : Fin 4 → X → X} {x y : X}
variable {F : (Index → X) → ℝ} {κ : ℝ}
theorem pure (e : ∀ a, Tiling H (kind tag) a → (∀ n, tag (a n) = false) → F a ≤ 1)
    (h : ∀ a, Tiling H (kind tag) a → (∀ n, tag (a n) = true) →
      F a ≤ κ ^ Fintype.card (Cell H)) : PureEstimate H (kind tag) F (fee tag κ) := by
  rintro a t ⟨b,z⟩
  unfold kind at z
  cases b
  · simpa [fee,z] using e a t z
  · simpa [fee,z] using h a t z

theorem reflect_pair [Finite X] (s : Reflects H (kind tag) turn F)
    (e : ∀ a, Tiling H (kind tag) a → (∀ n, tag (a n) = false) → F a ≤ 1)
    (h : ∀ a, Tiling H (kind tag) a → (∀ n, tag (a n) = true) →
      F a ≤ κ ^ Fintype.card (Cell H))
    (k : 0 ≤ κ) (p : tag x = true) (v : tag y = false) :
    F (pair H turn x y) ≤ κ ^ 2 := by
  have l : ∀ μ a, tag (turn μ a) = tag a := fun μ a => s.kinds μ _ _ rfl
  rw [← two_cells H p v (l 3 x) κ]
  exact finite_chessboard s (fun a => by unfold fee; split <;> positivity)
    (fun μ a => by rw [fee,l,fee]) (pure e h) (tiled ..)

end
end TargetThinVolume

#print axioms TargetThinVolume.pure
#print axioms TargetThinVolume.reflect_pair
