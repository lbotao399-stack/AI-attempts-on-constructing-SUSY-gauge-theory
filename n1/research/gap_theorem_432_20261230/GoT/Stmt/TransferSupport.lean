import GoT.Core
import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology

namespace GoT

/-- Matrix elements between vectors of energy at most `E` see only the symbol on the transfers.
[OA Energy norm (6); MG Uniform separation §1] -/
def Stmt.TransferSupport : Prop := ∀ T : Theory, Core T → ∀ V (h : Test) (E : ℝ), 0 < E →
  (∀ p : E4, ‖p‖ ≤ 4 * E → PoincareRep.symbol h p = 0) → ∀ v w : T.U.smooth,
    (v : T.H) ∈ T.U.low E → (w : T.H) ∈ T.U.low E → ⟪(w : T.H), (T.field V h v : T.H)⟫_ℂ = 0

end GoT
