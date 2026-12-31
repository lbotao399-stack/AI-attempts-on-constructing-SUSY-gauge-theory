import GoT.Core
import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology

namespace GoT

/-- Finitely many matrix elements at one point control a label of bounded dimension, up to multiples of
the identity. This makes the coefficients of an expansion unique.
[MG Descent §2, "a finite separating family of tests"] -/
def Stmt.Separation : Prop := ∀ T : Theory, Core T → ∀ (n : ℕ) (ℓ : T.L →ₗ[ℂ] ℂ),
  (∀ V, T.Static V → ℓ V = 0) →
  ∃ (F : Finset (T.U.smooth × T.U.smooth)) (K : ℝ), ∀ V ∈ T.dim n, ∀ (c : ℂ) (b : ℝ)
    (e : ℕ → Test), ShrinksTo 0 e →
    (∀ p ∈ F, ∀ᶠ j in atTop, ‖⟪(p.1 : T.H), (c • p.2 + T.field V (e j) p.2 : T.U.smooth)⟫_ℂ‖ ≤ b) →
    ‖ℓ V‖ ≤ K * b

end GoT
