import GoT.Core
import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology

namespace GoT

/-- A smeared field is the integral of a point field, a form bounded between energy powers.
[OA Energy norm (6); MG Descent §3] -/
def Stmt.PointField : Prop := ∀ T : Theory, Core T → ∀ V, ∃ (N : ℕ) (C : ℝ)
  (Φ : T.U.smooth →ₗ⋆[ℂ] T.U.smooth →ₗ[ℂ] ℂ),
  (∀ w v, ‖Φ w v‖ ≤ C * ‖(T.U.energy N w : T.H)‖ * ‖(T.U.energy N v : T.H)‖) ∧
  ∀ w v, Continuous (fun x => Φ (T.U.move (-x) w) (T.U.move (-x) v)) ∧
    ∀ h : Test, ⟪(w : T.H), (T.field V h v : T.H)⟫_ℂ =
      ∫ x, h x * Φ (T.U.move (-x) w) (T.U.move (-x) v)

end GoT
