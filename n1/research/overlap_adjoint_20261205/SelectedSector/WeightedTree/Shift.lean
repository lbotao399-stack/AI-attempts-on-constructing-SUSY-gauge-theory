import TreePaths.Integral
import B7ActualOldOriginalWilsonMajoranaGaugeConjugation432
import B7ActualOldPhysicalShiftFullGauge432
import B7ActualOldPhysicalOrderedWordGauge432
import XuGap.ActualU1GaugeContinuityU01

/-! Apply the upstream color-gauge lemmas to the literal U01 shift with its physical spin seam on every positive link. -/
namespace XuGap.WeightedTree
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open B7ActualOldPhysicalConjugation B7ActualOldPhysicalColorGauge
open MeasureTheory
open scoped Matrix
variable {n : ℕ} [NeZero n] (g : Site n → SU2) (U : Config n) (β m : ℝ)

theorem shift_eq (i : Fin 4) :
    shift U i = actualPhysicalShift n i (fun x => U (x,i)) (fun x => spinSeam x i) := by
  ext u v
  rw [actualPhysicalShift_apply]
  rfl

theorem shift_move (i : Fin 4) :
    shift (PatchGap.gauge g U) i = physicalGaugeConj n g (shift U i) := by
  rw [shift_eq,shift_eq]
  exact actualPhysicalShift_congr n i (fun x => U (x,i)) g (fun x => spinSeam x i)

end
end XuGap.WeightedTree
#print axioms XuGap.WeightedTree.shift_eq
#print axioms XuGap.WeightedTree.shift_move
