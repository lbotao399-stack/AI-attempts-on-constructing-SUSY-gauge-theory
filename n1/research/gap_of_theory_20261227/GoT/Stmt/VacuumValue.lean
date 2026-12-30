import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology

namespace GoT

/-- Each label has a vacuum value. It is invariant under rotations and vanishes on derivatives and on
charge variations. [OA Sectors, Theorem 4; MG Descent §2] -/
def Stmt.VacuumValue : Prop := ∀ T : Theory, Core T → ∃ vev : T.L →ₗ[ℂ] ℂ,
  (∀ V (h : Test), ⟪(T.Ω : T.H), (T.field V h T.Ω : T.H)⟫_ℂ = vev V * ∫ x, h x) ∧
  (∀ μ V, vev (T.der μ V) = 0) ∧ (∀ α V, vev (T.δ α V) = 0 ∧ vev (T.δb α V) = 0) ∧
  (∀ g V, vev (T.rot g V) = vev V) ∧ ∀ V, vev (T.star V) = conj (vev V)

end GoT
