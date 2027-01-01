import GoT.Core
import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology

namespace GoT

/-- Coefficients follow the motion of the two points along curves at time zero.
[MG Descent (4), (6), (7)] -/
def Stmt.ExpansionMotion : Prop := ∀ T : Theory, Core T → ∀ (n m : ℕ), ∀ V ∈ T.dim n, ∀ W ∈ T.dim m,
  ∀ (S : T.ShortDistance n m) (S₁ : T.ShortDistance (n + 2) m) (S₂ : T.ShortDistance n (m + 2)),
  ∀ κ, ∀ ℓ : T.L →ₗ[ℂ] ℂ, (∀ V, T.Static V → ℓ V = 0) →
    ∃ (C δ r : ℝ), 0 < δ ∧ 0 < r ∧ ∀ x y : ℝ → E4, ContDiff ℝ 1 x → ContDiff ℝ 1 y →
      (∀ t, x t 0 = 0 ∧ y t 0 = 0) → ∀ ρ : ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (x t, y t) ∈ Theory.Shape κ r ∧ dist (x t) (y t) ≤ ρ ∧
        ‖deriv x t‖ ≤ 1 ∧ ‖deriv y t‖ ≤ 1) →
      ‖ℓ (S.D (x 1) (y 1) V W) - ℓ (S.D (x 0) (y 0) V W) -
        ∫ t in (0 : ℝ)..1, ∑ μ, ((deriv x t μ : ℂ) * ℓ (S₁.D (x t) (y t) (T.der μ V) W) +
          (deriv y t μ : ℂ) * ℓ (S₂.D (x t) (y t) V (T.der μ W)))‖ ≤ C * ρ ^ δ

end GoT
