import BalanceDerive
import BalanceSupply
import BalanceSharp
import GapOfTheory
import TheoryConclusion

/-!
# The reduced assumptions imply the original spectral gap and sharp endpoint
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem gap : ReducedGap := by
  intro T s d a w
  exact GoT.gapOfTheory T (restore_all s d a w)

theorem sharp : ReducedSharp := by
  intro T s d a w
  exact GoT.Physical.sharp T (restore_all s d a w)

#print axioms CurrentBalance.gap
#print axioms CurrentBalance.sharp
end CurrentBalance
