import WkSupply
import WkSharp
import WkVacuum
import WkStable
import WkStrong
import CoreEnd

/-!
# The reduced assumptions imply the original spectral gap and sharp endpoint
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace WeakWard
variable {T : Theory}

theorem gap : Gap := by
  intro T s d a w
  exact GoT.gapOfTheory T (restore s d a w)

theorem sharp : ReducedSharp := by
  intro T s d a w
  exact GoT.Physical.sharp T (restore s d a w)

#print axioms WeakWard.gap
#print axioms WeakWard.sharp
end WeakWard
