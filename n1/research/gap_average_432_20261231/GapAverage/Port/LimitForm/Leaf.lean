import GapAverage.Port.SectorExpansion
import LatticeDag.SectorNodes
import GapAverage.Port.LimitForm.Series

/-! # The leaf `LimitFormBounded` -/

open GapAverage.Port

namespace LimitForm

/-- **The leaf.** -/
theorem limitFormBounded : LatticeDag.Sectors.LimitFormBounded := fun _ _ _ _ _ sp A r hA lim => limit_bound sp A r hA lim

end LimitForm
