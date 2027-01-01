import Mathlib.Analysis.Real.Sqrt
/-! Numerical half-chain reserve implies the strict unweighted
Neumann reserve when the shell includes its true diagonal 1. -/
noncomputable section
namespace Step17Source.Occupied.Marked
theorem actualOldNativeDetHalfReserveNormSmall432 (A S:ℝ)(hA:0≤A)(hS:1≤S)
    (h:Real.sqrt A*S≤1/2): A≤1/4:=by
  have h1:Real.sqrt A≤Real.sqrt A*S:=le_mul_of_one_le_right (Real.sqrt_nonneg _) hS
  have h2:=h1.trans h
  nlinarith [Real.sq_sqrt hA,Real.sqrt_nonneg A]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetHalfReserveNormSmall432
