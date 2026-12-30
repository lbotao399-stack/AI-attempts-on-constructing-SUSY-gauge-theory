import GoT.Core
import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology

namespace GoT

/-- The constant of the ring relation is the square of the condensate, `ξ = v²`.
[MG Descent §2, after (5)] -/
def Stmt.CondensateSquare : Prop := ∀ T : Theory, Core T → ∀ (S : T.ShortDistance 6 6) (ξ v : ℂ),
  T.RingAt S ξ →
  (∀ h : Test, ⟪(T.Ω : T.H), (T.field T.φ h T.Ω : T.H)⟫_ℂ = v * ∫ x, h x) → v ^ 2 = ξ

end GoT
