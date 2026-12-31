import TargetReconstruction.Cutoff.Translation
import TargetReconstruction.Cutoff.Words
import TargetReconstruction.Cutoff.Near

/-!
# The exact laws at a fixed period from finite cutoffs

The proofs of the statements in `Statements/Cutoff.lean`. The hypotheses (finite identities at each cutoff, convergence at a fixed period) are not proved here.
-/

namespace TargetReconstruction

theorem firstFromCutoff : FirstFromCutoff := firstFromCutoff_of wordsNode nearNode

theorem periodicFromCutoff : PeriodicFromCutoff := periodicFromCutoff_of firstFromCutoff turnsFromCutoff

end TargetReconstruction
