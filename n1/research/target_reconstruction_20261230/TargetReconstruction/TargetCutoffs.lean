import TargetReconstruction.TargetCutoffs.Step
import TargetReconstruction.TargetCutoffs.Algebra
import TargetReconstruction.TargetCutoffs.Wrapped
import TargetReconstruction.TargetCutoffs.Assemble
import TargetReconstruction.TargetCutoffs.Box
import TargetReconstruction.Cutoff

/-!
# The lattice of the target as a sequence of cutoffs

The proofs of the statements in `Statements/TargetCutoffs.lean`. The convergence of the values is a hypothesis there and is not proved here.
-/

namespace TargetReconstruction
open Filter Paper
open scoped Topology

theorem targetCutoffs : TargetCutoffs :=
  targetCutoffs_of stepExpectation stepTame linearExpectation evenCommutes oddAnticommutes wrappedLinear wrappedContinuous wrappedSeam wrappedStep

theorem boxWords : BoxWords := boxWords_of linearExpectation wrappedBox

end TargetReconstruction
