import XuGap.ApartRegions
import XuGap.MovingGraph
import XuGap.WeakVariation

/-!
# Vacuum subtraction for measurements on the physical sector

The translations are rescaled on the entire Hilbert space.
The same dense pool of local preparations works at every radius,
and every fixed member is eventually spacelike to the translated
support, uniformly on each compact set.
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped InnerProductSpace ComplexConjugate

namespace XuGap

variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

open Metric ContinuousLinearMap

variable {r : ℝ} (hr : 0 < r)

variable (A : H →L[ℂ] H)

theorem ContinuumSector.move_vac (x : Momentum) :
    S.move x X.fields.vacuum = X.fields.vacuum := S.fixed_of_ground X.ground _

end XuGap
