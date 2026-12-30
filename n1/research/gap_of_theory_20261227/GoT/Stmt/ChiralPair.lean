import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology

namespace GoT

/-- The chiral two-point function is the constant `v²`, for all tests.
[MG Descent §2, after (5)] -/
def Stmt.ChiralPair : Prop := ∀ T : Theory, Core T → ∀ v : ℂ,
  (∀ h : Test, ⟪(T.Ω : T.H), (T.field T.φ h T.Ω : T.H)⟫_ℂ = v * ∫ x, h x) → ∀ f g : Test,
    ⟪(T.Ω : T.H), (T.field T.φ f (T.field T.φ g T.Ω) : T.H)⟫_ℂ = v ^ 2 * (∫ x, f x) * ∫ x, g x

end GoT
