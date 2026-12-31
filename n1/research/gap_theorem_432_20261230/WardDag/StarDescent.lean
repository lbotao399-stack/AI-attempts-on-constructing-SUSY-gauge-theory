import GoT.Core
import WardDag.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- **N10.** The one-form `ā` descends from `∂φb`, and its curl has a primitive with the weights of a tensor.
Depends: `DescentForm`, `AdjointAlgebra`, `AxialReal`, `LabelAlgebra`, `RotationCovariance` (proved). SYM: through them.
The constant in `abar` was found by hand from `δR` and `J_trace`.
Source: MG Descent (1), (2), mirror image. Row 13. -/
def Ward.StarDescent : Prop := ∀ T : Theory, Core T →
  (∀ μ, T.abar μ ∈ T.dim 7 ∧ T.par (T.abar μ) = -T.abar μ ∧ T.δ 0 (T.abar μ) = T.der μ T.φb) ∧
  ∃ b, T.IsPrimitive b

end GoT
