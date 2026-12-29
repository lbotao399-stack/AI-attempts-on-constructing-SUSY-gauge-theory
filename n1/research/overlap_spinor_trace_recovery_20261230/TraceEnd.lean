import TraceSupply
import TraceSharp
import SpinConservation
import BalanceEnd

/-!
# The reduced assumptions imply the original spectral gap and sharp endpoint
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace TraceBalance
variable {T : Theory}

theorem gap : Gap := by
  intro T s d a w
  exact GoT.gapOfTheory T (restore s d a w)

theorem sharp : ReducedSharp := by
  intro T s d a w
  exact GoT.Physical.sharp T (restore s d a w)

#print axioms TraceBalance.gap
#print axioms TraceBalance.sharp
end TraceBalance
