import GoT.Lib.Spectral

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- Every Borel calculus matches the energy bands and the generators, and is Lorentz covariant. -/
def Stmt.CalculusLaws : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareRep H) (c : U.BorelCalculus),
    (∀ E v, v ∈ U.low E ↔ c.read ({p | p 0 ≤ E}.indicator 1) v = v) ∧
    (∀ f, BddSymbol f → ∀ E, (∀ p, E < p 0 → f p = 0) → ∀ (v : H) (w : U.smooth) (μ : Fin 4),
      (w : H) = c.read f v →
        (U.P μ w : H) = c.read (fun p => p μ * f p * forwardCone.indicator 1 p) v) ∧
    ∀ (A : SL2) f, BddSymbol f → ∀ v,
      U.lor A (c.read (fun p => f (lorentz A p)) v) = c.read f (U.lor A v)

end GoT
