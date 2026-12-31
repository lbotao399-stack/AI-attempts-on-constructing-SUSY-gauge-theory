import GoT.Core
import WardDag.Model
import XuGap.TensorLaw

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open Ward

/-- **T6.** The rotation that is trivial on the cohomology of `q`, and the splitting of all labels into spin tensors on
which it is the Cartan generator.
Depends: N3, N18 (complete reducibility), T4, `RotationCovariance`, `StaticField`, `VacuumValue` (proved). SYM: `rot_poly`,
`rot_dim`, `dim_finite`, `dim_mono`, `dim_top`, `field_injective`. Rows 7, 8. The second part is representation theory of `SL(2,ℂ) × SL(2,ℂ)`. -/
def Ward.HookExists : Prop := ∀ T : Theory, Core T → ∀ (M : Model T) (Fr : Frame M), ∃ (Hk : Hook M)
  (B₀ : XuGap.TensorBasis (Lab T)), XuGap.TensorLaw Fr.P B₀ ∧ Hk.W.act = B₀.axis XuGap.diagonalRate

end GoT
