import TargetReconstruction.ConservedFromBreaking.Difference
import TargetReconstruction.ConservedFromBreaking.Finite
import TargetReconstruction.ConservedFromBreaking.Compose
import TargetReconstruction.ConservedFromBreaking.Periods
import TargetReconstruction.ConservedFromBreaking.Rows

/-! # The conserved supercurrent from the lattice identity

The three statements of `Statements/ConservedFromBreaking.lean`. All are closed. The estimate `BreakingVanishes` of Step 25 is a hypothesis and is not proved. -/

namespace TargetReconstruction

/-- If the breaking vanishes at one period, the current is conserved there. -/
theorem conservedFromBreaking : ConservedFromBreaking := conservedFromBreaking_of differenceLimit finiteStep

end TargetReconstruction
