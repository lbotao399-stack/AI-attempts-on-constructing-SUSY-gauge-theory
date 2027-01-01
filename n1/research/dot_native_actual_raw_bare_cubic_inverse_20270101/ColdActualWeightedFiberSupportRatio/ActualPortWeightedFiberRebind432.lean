import Mathlib.Data.Complex.Basic
/-! Exact totalized zero-weight rebind of one common marked fibre
orientation. Useful on the complement of the actual cutoff support. -/
namespace Paper
theorem actualPortWeightedFiberRebind432 (κ ref z w : ℂ) (a c : ℝ)
    (h : c ≠ 0 → κ*z=ref*w) :
    κ*((↑(a*c):ℂ)*z)=ref*((↑(a*c):ℂ)*w) := by
  by_cases hzero:c=0
  · simp [hzero]
  · calc
      _ = (↑(a*c):ℂ)*(κ*z) := mul_left_comm _ _ _
      _ = (↑(a*c):ℂ)*(ref*w) := by rw [h hzero]
      _ = _ := (mul_left_comm _ _ _).symm
end Paper
#print axioms Paper.actualPortWeightedFiberRebind432
