import GoT.Core
import WardDag.Model

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open Ward

/-- **T3.** `T` is an upstream sector with its current multiplet.
Depends: its pieces `LorentzModel` (T3b), `FieldsModel` (T3c), `SectorModel` (T3d), `MultipletModel` (T3e). Rows 1, 2, 3.
The algebra and the charges are compiled on 4.32 (`same_support/Adapter.lean`). -/
def Ward.ModelExists : Prop := ∀ T : Theory, Core T → ∀ b : Base T, ∃ M : Model T, M.toBase = b

end GoT
