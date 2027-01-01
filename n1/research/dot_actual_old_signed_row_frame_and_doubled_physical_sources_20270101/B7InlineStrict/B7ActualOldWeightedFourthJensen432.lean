import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Weighted fourth power Jensen by two exact finite
Cauchy-Schwarz applications; no division by total mass and
no number-of-coordinates factor. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators

theorem actualOldWeightedFourthJensen432 {I:Type*}(S:Finset I)(a x:I→ℝ)
    (ha:∀i∈S,0≤a i):
    (∑i∈S,a i*x i)^4≤(∑i∈S,a i)^3*(∑i∈S,a i*(x i)^4):=by
  let A:=∑i∈S,a i
  let Q:=∑i∈S,a i*(x i)^2
  let B:=∑i∈S,a i*(x i)^4
  have hA:0≤A:=Finset.sum_nonneg ha
  have hQ:0≤Q:=Finset.sum_nonneg (fun i hi=>mul_nonneg (ha i hi) (sq_nonneg _))
  have h1:(∑i∈S,a i*x i)^2≤A*Q:=by
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S ha
      (fun i hi=>mul_nonneg (ha i hi) (sq_nonneg _))
      (fun i hi=>by ring_nf; exact le_rfl)
  have h2:Q^2≤A*B:=by
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S ha
      (fun i hi=>mul_nonneg (ha i hi) (by positivity))
      (fun i hi=>by ring_nf; exact le_rfl)
  calc
    _=((∑i∈S,a i*x i)^2)^2:=by ring
    _≤(A*Q)^2:=pow_le_pow_left₀ (sq_nonneg _) h1 2
    _=A^2*Q^2:=by ring
    _≤A^2*(A*B):=mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _=A^3*B:=by ring

end Step17Source.Occupied.Marked
