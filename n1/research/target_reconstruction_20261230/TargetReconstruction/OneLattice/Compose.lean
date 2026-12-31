import TargetReconstruction.OneLattice.Bound
import TargetReconstruction.OneLattice.Limit
import TargetReconstruction.OneLattice.Partition
import TargetReconstruction.OneLattice.Assembly

/-! # `ConvergesFromCutoffs` from `BoxWords` -/

namespace TargetReconstruction

/-- **The two limits of the lattice correlations on test functions of all points**, from the values of smeared words. -/
theorem convergesFromCutoffs_of_boxWords (w : BoxWords) : ConvergesFromCutoffs :=
  OneLattice.assemblyNode (OneLattice.limitNode OneLattice.boundNode) OneLattice.partitionNode w

end TargetReconstruction
