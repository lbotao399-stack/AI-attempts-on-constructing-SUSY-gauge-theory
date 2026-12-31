import TargetReconstruction.AverageInputs.Pair
import TargetReconstruction.AverageInputs.Root
import TargetReconstruction.AverageInputs.Sector
import TargetReconstruction.AverageInputs.Settle
import TargetReconstruction.AverageInputs.Square

/-! # The interaction and the target theorem from estimates on the average -/

namespace TargetReconstruction
open Average

/-- **Interaction in the sectors.** The two estimates on the average give a logarithmic pair and a Wick defect in almost every sector. -/
theorem interactionFromAverage : InteractionFromAverage :=
  interactionFromAverage_of (settleNode_of squareNode meanNode) logarithmNode defectNode

/-- **The root for the average.** No input speaks about a sector. -/
theorem rootFromAverage : RootFromAverage := rootFromAverage_of interactionFromAverage interactionFromPair

/-- The same, as a function of the inputs. -/
theorem superYangMills_of_averageInputs (X : AverageInputs) : Paper.SuperYangMills := rootFromAverage ⟨X⟩

end TargetReconstruction
