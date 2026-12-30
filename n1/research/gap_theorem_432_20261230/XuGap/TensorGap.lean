import XuGap.FixedTransfer
import XuGap.Resolution
import XuGap.TransferKernel

/-!
# Xu (1.3) and the invariant gap from the shell estimate

At fixed energy the coordinate derivatives and the divergence are given
only at the origin. Translation covariance supplies all the estimates
needed to interpolate. The bound on the annular smears is still an input.
-/

noncomputable section

open MeasureTheory Filter Topology Set

open scoped InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Left and right factors of the finite energy translations. On a common
ambient space they may act as the identity on the complement. -/
structure Translations (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  L : Spacetime → H →L[ℂ] H
  R : Spacetime → H →L[ℂ] H
  l0 : L 0 = 1
  r0 : R 0 = 1
  mulL : ∀ x y, L (x+y) = L x * L y
  mulR : ∀ x y, R (x+y) = R y * R x
  diffL : Differentiable ℝ L
  diffR : Differentiable ℝ R
  normL : ∀ x, ‖L x‖ ≤ 1
  normR : ∀ x, ‖R x‖ ≤ 1

variable {κ : Type*} [Fintype κ] [Nonempty κ]

variable [CompleteSpace H] {ι : Type*} [Fintype ι] [Nonempty ι]

variable {X : Type*} [MeasurableSpace X] {α : Type*}

end XuGap
