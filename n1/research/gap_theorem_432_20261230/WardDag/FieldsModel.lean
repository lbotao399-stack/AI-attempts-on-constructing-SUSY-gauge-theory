import GoT.Core
import WardDag.Pins

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open Ward

/-- **T3c.** Charges and point fields on names. Depends: `PointField`, `PointBlocks`, `FieldTranslation`,
`AdjointAlgebra`, `VacuumValue`. SYM: charges, `variation`, locality, adjoints. Row 2. -/
def Ward.FieldsModel : Prop := ∀ T : Theory, Core T → ∀ b : Base T,
  ∃ Φ : XuGap.ContinuumFields b.J.resolution (Bool × Lab T), FieldPins b Φ

end GoT
