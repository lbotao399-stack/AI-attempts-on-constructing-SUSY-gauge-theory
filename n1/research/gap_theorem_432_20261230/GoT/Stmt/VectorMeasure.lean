import GoT.Lib.Spectral

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- Each vector has a finite spectral measure on the forward cone. [Bochner's theorem for the orbit] -/
def Stmt.VectorMeasure : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareRep H), U.SpectrumIn forwardCone → ∀ v : H, ∃ μ : Measure E4, IsFiniteMeasure μ ∧
      μ forwardConeᶜ = 0 ∧ ∀ x, ⟪v, U.trans x v⟫_ℂ = ∫ p, character x p ∂μ

end GoT
