import GoT.Lib.Terms
import GoT.Defs

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology

namespace GoT

/-- A smeared translation is bounded by the supremum of its symbol on the spectrum.
[spectral theorem for the translation group, used throughout MG Uniform separation §1] -/
def Stmt.SymbolBound : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareRep H) (S : Set E4), IsClosed S → U.SpectrumIn S → ∀ (f : Test) (C : ℝ),
      (∀ p ∈ S, ‖PoincareRep.symbol f p‖ ≤ C) → ∀ v, ‖∫ x, f x • U.trans x v‖ ≤ C * ‖v‖

end GoT
