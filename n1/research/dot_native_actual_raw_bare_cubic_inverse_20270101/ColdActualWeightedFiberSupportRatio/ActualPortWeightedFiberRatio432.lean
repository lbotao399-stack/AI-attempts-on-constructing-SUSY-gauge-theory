import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
/-! Cancellation of the same fixed nonzero reference constants in the
exact marked and empty numerators, with zero denominator allowed. -/
namespace Paper
theorem actualPortWeightedFiberRatio432 (κ ref z z0 w w0 : ℂ)
    (hκ:κ≠0) (href:ref≠0) (h:κ*z=ref*w) (h0:κ*z0=ref*w0) :
    z/z0=w/w0 := by
  rw [←mul_div_mul_left _ _ hκ,h,h0,mul_div_mul_left _ _ href]
end Paper
#print axioms Paper.actualPortWeightedFiberRatio432
