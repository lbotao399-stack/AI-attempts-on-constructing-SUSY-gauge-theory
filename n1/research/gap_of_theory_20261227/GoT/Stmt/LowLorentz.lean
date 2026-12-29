import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace ComplexOrder
open Complex Matrix Filter Topology

namespace GoT

/-- Lorentz maps move the energy bands by a bounded factor, and space rotations keep them.
[MG Sector §3] -/
def Stmt.LowLorentz : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareRep H), U.SpectrumIn forwardCone → ∀ (A : SL2) (c : ℝ),
      ((c : ℂ) • (1 : M2) - A.1ᴴ * A.1).PosSemidef → ∀ E, 0 ≤ E → ∀ v ∈ U.low E,
        U.lor A v ∈ U.low (c * E)

end GoT
