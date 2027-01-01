import GapAverage.Charges
import GapAverage.Compose
import GapAverage.Expansion
import GapAverage.Frames.Exists
import GapAverage.Frames.Expansion
import GapAverage.Frames.Half
import GapAverage.Frames.Laws
import GapAverage.Frames.Mixture
import GapAverage.Rank

/-! # The mass gap from the average -/

namespace GapAverage

/-- **The mass gap from estimates on the average.** -/
theorem gapFromAverage : GapFromAverage :=
  gapFromAverage_of rankNode Frames.frameNode Frames.lawsNode Frames.mixtureNode Frames.expansionNode Frames.halfNode chargeNode sectorExpansion

/-- The same for given inputs. -/
theorem superYangMillsWithGap_of_averageInputs (X : GapAverageInputs) : GapFromTarget.SuperYangMillsWithGap := gapFromAverage ⟨X⟩

end GapAverage
