import GoT.Core
import WardDag.Model

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open Ward

/-- **T2.** The joint spectral measure of `T` is an upstream `JointSpectrum`.
Depends: `JointSpectrum`, `EnergyDense` (proved). SYM: `spectrum`. Row 1. -/
def Ward.SpectrumModel : Prop := ∀ T : Theory, Core T → Nonempty (Base T)

end GoT
