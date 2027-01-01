import GoT.Core
import WardDag.Model

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open Ward

/-- **T7.** `B*` is the top of a table of undotted spin 2.
Depends: the clause `top` of `Model`, `RotationCovariance` (proved). SYM: `rot_poly`. Row 6. -/
def Ward.TensorExists : Prop := ∀ T : Theory, Core T → ∀ (M : Model T) (Fr : Frame M),
  Nonempty (XuGap.SpecialTensor Fr.R)

end GoT
