import Mathlib
import MassGapBootstrap

/-!
# The positive-energy phase and the residual unit-band generator
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

def inTransferBand (A : X →L[ℂ] X) (j : ℕ) : Prop :=
  ‖A - (j * Complex.I) • (1 : X →L[ℂ] X)‖ ≤ 1

end XuGap
