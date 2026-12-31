import GapAverage.Port.LimitForm.Leaf
import GapAverage.Port.PointForm.Field
import GapAverage.Port.PointForm.Product
import GapAverage.Port.SectorExpansion
import GapAverage.Port.SectorRoot.Leaf

/-! # The expansion of the average holds in almost every sector -/

namespace GapAverage

/-- **The short-distance expansion passes from the average to almost every sector**, with the same coefficients. -/
theorem sectorExpansion : Port.SectorExpansion :=
  LatticeDag.Sectors.sectorExpansion_of_leaves SectorRoot.localization PointForm.productsConverge PointForm.fieldAtPoint LimitForm.limitFormBounded

end GapAverage
