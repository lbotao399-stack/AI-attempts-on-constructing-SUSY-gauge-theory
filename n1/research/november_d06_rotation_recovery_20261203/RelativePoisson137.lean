import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

namespace D06RelativePoisson137

/-- Polynomial residual, independent of nonvanishing of 1-zq (ties included). -/
theorem relative_residual {R : Type*} [CommRing R] (z q o : R) (T : ℕ) :
    o - (1-z*q)*((∑ s ∈ Finset.range T, (z*q)^s)*o) = (z*q)^T * o := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, mul_add, ← sub_sub, ih, pow_succ]
    ring

/-- Mid-spectrum ratio squared gives the doubled clock, not an independent trace. -/
theorem double_clock (q o : ℝ) (s : ℕ) :
    (q^s * o)^2 = q^(2*s) * o^2 := by
  rw [mul_pow, Nat.mul_comm, pow_mul]

#print axioms relative_residual
#print axioms double_clock
end D06RelativePoisson137
