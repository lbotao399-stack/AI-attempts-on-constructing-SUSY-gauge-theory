import ComponentBound.Tail

/-! Evaluate the second moment after the square root. The power of the derivative constant is exactly the word length. -/
namespace XuGap.ComponentBound
noncomputable section
open scoped BigOperators

open Filter Topology MeasureTheory
open scoped ENNReal
open Guarded (factor fourth)
variable {K R D B μ : ℝ} {d n : ℕ}

def moment (K : ℝ) (n d : ℕ) :=
  Real.sqrt (((2*n).factorial:ℝ)*Real.exp (3/4)) * (4*(1+K)*((d:ℝ)+1))^n

theorem moment_pos (hk : 0 < K) (n d : ℕ) : 0 ≤ moment K n d := by
  unfold moment
  positivity

theorem root (hk : 0 < K) (n d : ℕ) :
    (ENNReal.ofReal ((1:ℝ)^2*((2*n).factorial:ℝ)*
      (4*(1+K)*((d:ℝ)+1))^(2*n)*Real.exp (3/4)))^(1/2:ℝ) =
    ENNReal.ofReal (moment K n d) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),← Real.sqrt_eq_rpow]
  unfold moment
  rw [show (1:ℝ)^2*((2*n).factorial:ℝ)*(4*(1+K)*((d:ℝ)+1))^(2*n)*Real.exp (3/4) =
    (((2*n).factorial:ℝ)*Real.exp (3/4)) * ((4*(1+K)*((d:ℝ)+1))^n)^2 by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]

end
end XuGap.ComponentBound
#print axioms XuGap.ComponentBound.moment
#print axioms XuGap.ComponentBound.moment_pos
#print axioms XuGap.ComponentBound.root
