import Mathlib

/-!
# From C.1 to untruncated output columns

For bounded input energy sum over every unit output interval. Two
extra time derivatives give an explicit telescoping majorant. The
strong exhaustion on vectors need not converge in norm a priori.
-/

noncomputable section

open MeasureTheory Real Filter Topology

namespace XuGap

theorem band_telescope (j : ℕ) :
    1 / (1+(j : ℝ))^2 ≤ 2 * (1 / (1+j) - 1 / (1+((j+1 : ℕ) : ℝ))) := by
  push_cast
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

end XuGap
