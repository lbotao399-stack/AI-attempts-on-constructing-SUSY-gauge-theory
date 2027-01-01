import GoT.Core
import GoT.Lib.Spectral

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- **N16.** Upstream's conclusion, in our notation, gives `MassGap`.
Depends: `EnergyDense`, `JointSpectrum` (proved). SYM: `spectrum`, `vacuum_*`.
Source: MG Sector (2). Last step, after the target. -/
def Ward.GapBack : Prop := ∀ T : Theory, Core T → ∀ (K : T.U.Calculus) (e : ℝ), 0 < e →
  T.U.low e = Submodule.span ℂ {(T.Ω : T.H)} → (∀ v, K.μ v (gapped e)ᶜ = 0) → MassGap T

end GoT
