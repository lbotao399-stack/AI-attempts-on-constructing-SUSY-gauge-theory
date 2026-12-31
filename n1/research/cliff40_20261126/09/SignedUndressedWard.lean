import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace SignedUndressedWard

/-- Scalar consequence of Pfaffian-square determinant bound. The Gram
determinant inequality and its forest factorization are analytic inputs. -/
theorem pfaffian_bound (p K : ℝ) (m : ℕ) (_hp : 0 ≤ p) (hK : 0 ≤ K)
    (h : p^2 ≤ (K^m)^2) : p ≤ K^m := by
  have hx : 0 ≤ K^m := pow_nonneg hK _
  by_contra! hlt
  have hh := mul_lt_mul_of_pos_right hlt (lt_of_le_of_lt hx hlt)
  have hh' := mul_le_mul_of_nonneg_left hlt.le hx
  nlinarith

/-- At most one nonzero atom per external owner: the product
majorant has an extensive exponential budget, no smallness needed. -/
theorem owner_product_exp {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) :
    (∏ i ∈ S, (1+a i)) ≤ Real.exp (∑ i ∈ S, a i) := by
  classical
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i hi => by linarith [ha i hi])
    (fun i _ => by linarith [Real.add_one_le_exp (a i)])

/-- Inflating an auxiliary Grassmann radius cannot make the quadratic
vertex branching ratio arbitrarily small. -/
theorem quadratic_radius_floor (H : ℝ) (h : 1 < H) :
    1 ≤ H^2/(H*(H-1)) := by
  apply (le_div_iff₀ (by positivity : 0 < H*(H-1))).2
  nlinarith

/-- Source-cycle lower at fixed per-site weight, independently of any
Gram cancellations elsewhere. -/
theorem cycle_weight_floor (r w c : ℝ) (n : ℕ)
    (hr : 1 ≤ r) (hw : 0 ≤ w) (hc : 0 ≤ c) :
    r^n ≤ r^n * Real.exp (w*c) := by
  have he : 1 ≤ Real.exp (w*c) :=
    Real.one_le_exp (mul_nonneg hw hc)
  simpa using mul_le_mul_of_nonneg_left he (pow_nonneg (by linarith : 0 ≤ r) n)

#print axioms pfaffian_bound
#print axioms owner_product_exp
#print axioms quadratic_radius_floor
#print axioms cycle_weight_floor
end SignedUndressedWard
