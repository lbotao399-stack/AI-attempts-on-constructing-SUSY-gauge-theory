import XuGap.SpinTurnBand
import XuGap.TurnVariation
import XuGap.EvenWeight

/-!
# The two inner weights from a single supercharge transformation

The normalization of the charges is the same in both Lorentz frames.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {u v : WeylPair} {g : L} {E j : ℝ} {e : GapScale} {D Y : ℝ → H →L[ℂ] H} {w : ℂ}

variable (a : SpinTurn X g E u v) (h : SliceTurn X.action g e (boostFactor E j) D Y)

include a h in
theorem SpinTurn.inner_left :
    SliceTurn X.action g e (boostFactor E (j+1/2))
      (variationSlice (X.columnQ e u) D) (variationSlice (X.columnQ e v) Y) := by
  rw [boostFactor_add]
  refine h.variation (a.left.scale (rootScale e)) ?_ (boostFactor_conj _ _)
  simp only [map_smulₛₗ,X.spin_adjoint]
  exact a.right.scale _

include a h in
theorem SpinTurn.inner_right :
    SliceTurn X.action g e (boostFactor E (j+1/2))
      (variationSlice (X.columnBar e u) D) (variationSlice (X.columnBar e v) Y) := by
  rw [boostFactor_add]
  refine h.variation (a.right.scale (rootScale e)) ?_ (boostFactor_conj _ _)
  simp only [map_smulₛₗ,X.bar_adjoint]
  exact a.left.scale _

#print axioms XuGap.SpinTurn.inner_left
#print axioms XuGap.SpinTurn.inner_right

end XuGap
