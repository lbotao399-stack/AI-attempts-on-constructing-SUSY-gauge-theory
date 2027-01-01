import TargetCellBounds.Torus

/-! The two symmetries needed of a real nonnegative function on the reflected tilings. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
  {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ}


structure Reflects (H : ℕ) (Ty : T → X → Prop) (ρ : Fin 4 → X → X)
    (F : (Index → X) → ℝ) : Prop where
  kinds : ∀ μ t x, Ty t x → Ty t (ρ μ x)
  nonneg : ∀ a, Tiling H Ty a → 0 ≤ F a
  shift : ∀ a, Tiling H Ty a → ∀ q : Index, F (fun n => a (n + q)) = F a
  square : ∀ a, Tiling H Ty a → ∀ μ,
    F a ^ 2 ≤ F (up H ρ μ a) * F (dn H ρ μ a)

def PureEstimate (H : ℕ) (Ty : T → X → Prop) (F : (Index → X) → ℝ) (w : X → ℝ)
    [NeZero H] : Prop :=
  ∀ a, Tiling H Ty a → (∃ t, ∀ n, Ty t (a n)) → F a ≤ ∏ p : Cell H, w (a (rep p))

end
end TargetReconstruction.Cells
