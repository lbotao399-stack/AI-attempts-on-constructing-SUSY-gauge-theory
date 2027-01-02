import TargetThinVolume.Expansion
import TargetThinVolume.Limit

/-! One unnormalized numerator for each placement and one common nonzero vacuum per cutoff. The repeated-cell series is required only on homogeneous occupied boards. -/

namespace TargetThinVolume
noncomputable section
open TargetReconstruction.Cells TargetReconstruction.Cells.Board
open scoped BigOperators
variable {H : ℕ} [NeZero H] {X : Type} {tag : X → Bool}
  {turn : Fin 4 → X → X} {x y : X}
variable {F : (Index → X) → ℝ} {κ : ℝ}
open Filter Topology
variable {G : ℕ → (Index → X) → ℝ}
variable {Z : ℕ → ℂ} {N : ℕ → (Index → X) → ℂ} {v : ℂ}
def ratio (N : ℕ → (Index → X) → ℂ) (Z : ℕ → ℂ) (n : ℕ) (a : Index → X) : ℝ :=
  ‖N n a / Z n‖

def repeated (H : ℕ) [NeZero H] (κ : ℝ) (Z z : ℂ) : Prop :=
  ∃ (k m : ℕ) (w ρ r M U b : ℝ), 0 < ρ ∧ 0 < r ∧ 1 ≤ M ∧ 0 ≤ U ∧
    series (Cell H) k m w ρ r M U b Z z ∧ perCell k m w ρ r M U b ≤ κ

theorem repeated_bound {z ζ : ℂ} (a : repeated H κ ζ z) (p : ζ ≠ 0) :
    ‖z / ζ‖ ≤ κ ^ Fintype.card (Cell H) := by
  obtain ⟨k,m,w,ρ,r,M,U,b,x,y,g,u,h,l⟩ := a
  have q := base_pos k m w x y g
  exact (filled h x y g u p).trans (pow_le_pow_left₀
    (div_nonneg (mul_nonneg u (Real.exp_pos _).le) q.le) l _)

def torus (κ : ℝ) (v : ℂ) : Prop :=
  ∃ (H : ℕ) (_ : NeZero H) (X : Type) (_ : Finite X)
      (tag : X → Bool) (turn : Fin 4 → X → X) (x y : X)
      (Z : ℕ → ℂ) (N : ℕ → (Index → X) → ℂ) (F : (Index → X) → ℝ),
    tag x = true ∧ tag y = false ∧ (∀ᶠ n in atTop, Z n ≠ 0) ∧
    compatible H tag turn (ratio N Z) ∧
    (∀ a, Tiling H (kind tag) a → Tendsto (fun n => ratio N Z n a) atTop (𝓝 (F a))) ∧
    (∀ a, Tiling H (kind tag) a → (∀ j, tag (a j) = false) →
      ∀ᶠ n in atTop, N n a = Z n) ∧
    (∀ a, Tiling H (kind tag) a → (∀ j, tag (a j) = true) →
      ∃ᶠ n in atTop, repeated H κ (Z n) (N n a)) ∧
    Tendsto (fun n => N n (pair H turn x y) / Z n) atTop (𝓝 v)

end
end TargetThinVolume

#print axioms TargetThinVolume.ratio
#print axioms TargetThinVolume.repeated
#print axioms TargetThinVolume.repeated_bound
#print axioms TargetThinVolume.torus
