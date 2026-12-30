import GoT.Core
import WardDag.Model

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open Ward

/-- **Goal.** Depends: T1-T3, T5-T11, N16 and the glue lemma (`WardLib/Glue.lean`). -/
def Ward.Goal : Prop := ∀ T : Theory, Core T → MassGap T

end GoT
