import Mathlib.Data.Real.Basic
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.Linarith
namespace XuGap
open scoped BigOperators
/-- Original same-q inverse products in (27) leave one geometric
ratio L^{-1+2δ}≤3/4 at fixed plateau L≥2, δ=.01. The total correction
has no depth loss. -/
theorem actualShortCoordinateGeom (r:ℝ) (hr:0≤r) (hr':r≤3/4) (n:Nat):
    ∑ i∈Finset.range n,r^i≤4:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_range_succ',pow_zero]
    have he:∑ i∈Finset.range n,r^(i+1)=r*(∑ i∈Finset.range n,r^i):=by
      simp only [pow_succ,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    rw [he]
    have h:=mul_le_mul_of_nonneg_left ih hr
    linarith
#print axioms actualShortCoordinateGeom
end XuGap
