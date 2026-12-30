import XuGap.PhysicalLift
import XuGap.SliceMove

/-!
# Matrix elements of the two projected translation waves
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped InnerProductSpace ComplexConjugate

namespace XuGap

variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

theorem ContinuumSector.read_origin (a : ι) (z : Momentum)
    (u v : S.resolution.smooth) :
    (X.fields.form a).read 0 (S.translate (-z) u) (S.translate (-z) v) =
      (X.fields.form a).read z u v := by
  simpa using X.translate a z (-z) u v

end XuGap
