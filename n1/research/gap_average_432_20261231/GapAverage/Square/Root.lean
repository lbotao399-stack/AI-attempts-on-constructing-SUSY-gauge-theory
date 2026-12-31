import GapAverage.Root
import GapAverage.Square.Bilinear
import GapAverage.Square.Compose
import GapAverage.Square.Labels
import GapAverage.Square.Pair
import GapAverage.Square.Ring

/-! # The mass gap, with every clause of the gap about the average -/

namespace GapAverage

/-- **The last four clauses in the sectors.** -/
theorem fourInSectors : FourInSectors :=
  fourInSectors_of rankNode Frames.frameNode Frames.lawsNode Frames.mixtureNode Frames.halfNode chargeNode sectorExpansion
    Square.labelsNode Square.ringNode Square.valueNode Square.condensateNode Square.pairNode

/-- **The mass gap from inputs that speak about the average only.** -/
theorem gapFromAllAverage : GapFromAllAverage := gapFromAllAverage_of fourInSectors gapFromAverage

end GapAverage
