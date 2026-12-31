import TargetCellBounds.ReflectedKernel

/-! Use the two-vector form of reflection positivity to derive the precise board inequality. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {H : ℕ} [NeZero H] {X T : Type} {Ty : T → X → Prop}
  {a : Index → X} {ρ : Fin 4 → X → X} {w : X → ℝ}


structure PositivePairs (H : ℕ) (Ty : T → X → Prop) (ρ : Fin 4 → X → X)
    (A : (Index → X) → ℂ) : Prop where
  kinds : ∀ μ t x, Ty t x → Ty t (ρ μ x)
  shift : ∀ a, Tiling H Ty a → ∀ q : Index, ‖A (fun n => a (n + q))‖ = ‖A a‖
  positive : ∀ a, Tiling H Ty a → ∀ μ (u v : ℂ),
    0 ≤ ‖u‖^2 * (A (up H ρ μ a)).re + ‖v‖^2 * (A (dn H ρ μ a)).re +
      2 * (star u * v * A a).re

omit [NeZero H] in
theorem PositivePairs.reflects {A : (Index → X) → ℂ} (h : PositivePairs H Ty ρ A) :
    Reflects H Ty ρ (fun a => ‖A a‖) := by
  refine ⟨h.kinds,fun _ _ => norm_nonneg _,h.shift,?_⟩
  intro a ha μ
  have hp := h.positive a ha μ
  have h₁ : 0 ≤ (A (up H ρ μ a)).re := by simpa using hp 1 0
  have h₂ : 0 ≤ (A (dn H ρ μ a)).re := by simpa using hp 0 1
  exact (two_by_two h₁ h₂ hp).trans
    (mul_le_mul (Complex.re_le_norm _) (Complex.re_le_norm _) h₂ (norm_nonneg _))

end
end TargetReconstruction.Cells
