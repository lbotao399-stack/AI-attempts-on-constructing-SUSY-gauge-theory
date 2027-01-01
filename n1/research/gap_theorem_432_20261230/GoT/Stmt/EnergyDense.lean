import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology

namespace GoT

/-- The Hamiltonian is symmetric and positive on smooth vectors, at least `E` on the complement of
the band `[0, E]`, and vectors of bounded energy are dense in each energy norm.
[OA Operators §1; MG Descent §1] -/
def Stmt.EnergyDense : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareRep H), U.SpectrumIn forwardCone →
      (∀ μ (v w : U.smooth), ⟪(w : H), (U.P μ v : H)⟫_ℂ = ⟪(U.P μ w : H), (v : H)⟫_ℂ) ∧
      (∀ v : U.smooth, 0 ≤ (⟪(v : H), (U.P 0 v : H)⟫_ℂ).re) ∧
      (∀ E, 0 ≤ E → ∀ v : U.smooth, (∀ w ∈ U.low E, ⟪w, (v : H)⟫_ℂ = 0) →
        E * ‖(v : H)‖ ^ 2 ≤ (⟪(v : H), (U.P 0 v : H)⟫_ℂ).re) ∧
      ∀ (v : U.smooth) (k : ℕ), ∀ s > 0, ∃ E, 0 ≤ E ∧ ∃ w : U.smooth, (w : H) ∈ U.low E ∧
        ‖(U.energy k (v - w) : H)‖ < s

end GoT
