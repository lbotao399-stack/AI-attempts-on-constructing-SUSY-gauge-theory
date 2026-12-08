import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp

namespace SecondChaosAlgebra

-- Left and right tensor factors are lifted into one associative ring.
theorem second_chaos_split {R : Type*} [Ring R] (p q : R) :
    1 - p * q = (1-p) + (1-q) - (1-p)*(1-q) := by
  noncomm_ring

theorem tensor_defect_positive_parts {R : Type*} [Ring R] (p q : R) :
    (1-p)+(1-q)-2*((1-p)*(1-q)) =
      (1-p)*q + p*(1-q) := by
  noncomm_ring

-- Quadratic-form version: the complementary tensor projections are positive.
theorem overlap_le_half (c b u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : b-2*c = u+v) : c ≤ b/2 := by
  linarith

theorem second_chaos_form (c b : ℝ) (hc : 0 ≤ c) (hcb : c ≤ b/2) :
    b/2 ≤ b-c ∧ b-c ≤ b := by
  constructor <;> linarith

theorem weighted_overlap_le_half {ι : Type*} (s : Finset ι)
    (w b c : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ∀ i ∈ s, 2*c i ≤ b i) :
    2*(∑ i ∈ s, w i*c i) ≤ ∑ i ∈ s, w i*b i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  calc
    2*(w i*c i) = w i*(2*c i) := by ring
    _ ≤ w i*b i := mul_le_mul_of_nonneg_left (h i hi) (hw i hi)

theorem sqrt_product_ratio (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : 0 < x+y) : Real.sqrt (x*y)/(x+y) ≤ 1/2 := by
  apply (div_le_iff₀ hxy).2
  have hs : (Real.sqrt (x*y))^2 = x*y := Real.sq_sqrt (mul_nonneg hx hy)
  have hp : 0 ≤ Real.sqrt (x*y) := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (Real.sqrt x-Real.sqrt y),
    Real.sq_sqrt hx, Real.sq_sqrt hy, sq_nonneg (x-y)]

theorem product_ratio_max (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : 0 < x+y) : x*y/(x+y) ≤ max x y / 2 := by
  apply (div_le_iff₀ hxy).2
  rcases le_total x y with h|h
  · rw [max_eq_right h]
    nlinarith [mul_nonneg hy (sub_nonneg.mpr h)]
  · rw [max_eq_left h]
    nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]

-- Noncommuting resolvent algebra: both displayed inverses are genuine inverse receipts.
theorem inverse_split {R : Type*} [Ring R] (A B C I_A I_B : R)
    (ha : A=B-C) (hA : A*I_A=1) (hB : I_B*B=1) :
    I_A=I_B+I_B*C*I_A := by
  calc
    I_A = (I_B*B)*I_A := by rw [hB, one_mul]
    _ = I_B*A*I_A+I_B*C*I_A := by rw [ha]; noncomm_ring
    _ = I_B+I_B*C*I_A := by rw [mul_assoc I_B A I_A, hA, mul_one]

#print axioms second_chaos_split
#print axioms tensor_defect_positive_parts
#print axioms overlap_le_half
#print axioms second_chaos_form
#print axioms weighted_overlap_le_half
#print axioms sqrt_product_ratio
#print axioms product_ratio_max
#print axioms inverse_split

end SecondChaosAlgebra
