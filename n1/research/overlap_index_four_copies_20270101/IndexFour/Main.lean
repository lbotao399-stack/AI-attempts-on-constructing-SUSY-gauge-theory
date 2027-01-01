import IndexFour.Compared
import IndexFour.Inter
import IndexFour.FrameNorm
import IndexFour.Sums
import IndexFour.Edge
import IndexFour.Weight
import IndexFour.Cube
import IndexFour.Count
import IndexFour.PairProof

/-!
All statements of `Statements.lean` are proved here. The refined links (`Tower`) stay the only hypothesis of the divisibility.
-/

namespace IndexFour
open XuGap.ActualFiniteSU2OverlapU01

/-- On a fine enough lattice there is an almost parallel pair. -/
theorem pairExists : PairExists := pairExists_of edgeDecay lengthKept weights cubeData count

/-- The open statements hold. -/
theorem proved : Open := ⟨pairExists, frameComm, intertwiner, sumIndex, copyIndex, trivialColour⟩

/-- **The actual adjoint index is divisible by four** at every field in the plaquette support, once the links can be refined. -/
theorem four_dvd_index_of_refined (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (support : gaugeDensity r.beta U ≠ 0) (T : Tower (box r.geometry.n) U) : 4 ∣ XuGap.OriginalMeasure.indexValue r U :=
  four_dvd_index_of_tower proved r U support T

example : PairExists := pairExists
example : FrameComm := frameComm
example : Intertwiner := intertwiner
example : SumIndex := sumIndex
example : CopyIndex := copyIndex
example : TrivialColour := trivialColour
example : Compare := compare

end IndexFour

#print axioms IndexFour.proved
#print axioms IndexFour.four_dvd_index_of_refined
