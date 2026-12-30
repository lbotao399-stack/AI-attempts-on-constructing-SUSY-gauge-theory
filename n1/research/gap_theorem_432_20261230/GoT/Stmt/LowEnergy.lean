import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology

namespace GoT

/-- Vectors of bounded energy are smooth, and energy and momentum are bounded on them.
[OA Operators §1; MG Uniform separation §1] -/
def Stmt.LowEnergy : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareRep H), U.SpectrumIn forwardCone → ∀ E, 0 ≤ E →
      IsClosed (U.low E : Set H) ∧ U.low E ≤ U.smooth ∧
      (∀ x, ∀ v ∈ U.low E, U.trans x v ∈ U.low E) ∧
      ∀ μ (v : U.smooth), (v : H) ∈ U.low E →
        (U.P μ v : H) ∈ U.low E ∧ ‖(U.P μ v : H)‖ ≤ E * ‖(v : H)‖

end GoT
