import LimitForm.Series
import LatticeDag.SectorNodes

/-! # The leaf `LimitFormBounded` -/

namespace LimitForm

/-- **The leaf.** -/
theorem limitFormBounded : LatticeDag.Sectors.LimitFormBounded := fun _ _ _ _ _ sp A r hA lim => limit_bound sp A r hA lim

end LimitForm
