import GoT.Lib.Spectral

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- Bounded Borel functions of energy and momentum, from the vector measures. -/
def Stmt.BorelCalculus : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareRep H), U.SpectrumIn forwardCone → Nonempty U.BorelCalculus

end GoT
