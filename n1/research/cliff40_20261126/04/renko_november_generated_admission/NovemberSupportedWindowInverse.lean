import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NoncommRing

namespace NovemberSupportedWindowInverse

/-- Exact principal-column residual identity, no inverse of the unpinned
physical operator. A and B are two-sided as supplied by a positive gap. -/
theorem defect_difference {R : Type*} [Ring R] (M F I E : R)
    (hI : I*M=1) (hE : E=M*F-1) :
    F-I=I*E := by
  rw [hE,mul_sub,←mul_assoc,hI,one_mul,mul_one]

theorem finite_neumann {R : Type*} [Ring R] (E : R) (n : ℕ) :
    (1+E)*(∑ k ∈ Finset.range n, (-E)^k)=1-(-E)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ']
    noncomm_ring

theorem row_defect (A P e1 e2 q1 q2 : ℝ)
    (h1 : q1 ≤ A*P*e1) (h2 : q2 ≤ A*P*e2) :
    q1+q2 ≤ A*P*(e1+e2) := by nlinarith

theorem hit_defect (A P H C e1 e2 h1 h2 : ℝ)
    (ha : h1 ≤ C*A*P*e1)
    (hb : h2 ≤ H*P*e2+A*(C*P)*e2) :
    h1+h2 ≤ C*(A*P*(e1+e2))+H*P*e2 := by nlinarith

/-- Exponential boundary shell expense paid strictly from separate weight. -/
theorem shell_payment (β N d : ℝ) (hβ : 0 ≤ β) (h : N ≤ d) :
    Real.exp (β*d) ≤ Real.exp (-β*N) * Real.exp (2*β*d) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hβ (sub_nonneg.mpr h)]

/-- Separate micro diameter reserve after the final inverse far product. -/
theorem double_micro_margin (c s B : ℝ) (_hc : 0 ≤ c)
    (hs : 6*s ≤ c) (hB : 0 ≤ B) :
    Real.exp (3*s*B) * Real.exp (-c*B) ≤ Real.exp (-(c/2)*B) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hB (sub_nonneg.mpr hs)]

theorem nested_fee (P q q' x y : ℝ) (hx : x ≤ P*q) (hy : y ≤ P*q') :
    x+y ≤ P*(q+q') := by nlinarith

theorem linked_diameter {a b x : ℝ} (h : x ≤ a+b) (s : ℝ)
    (hs : 0 ≤ s) :
    Real.exp (s*x) ≤ Real.exp (s*a)*Real.exp (s*b) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hs (sub_nonneg.mpr h)]

theorem geometry_floors (B : ℕ) (hB : 8 ≤ B) :
    B ≤ 8*(B/4) ∧ B ≤ 3*(B/2) ∧ B/2+B/4 ≤ B ∧ (B/2)/2=B/4 := by
  omega

#print axioms defect_difference
#print axioms finite_neumann
#print axioms row_defect
#print axioms hit_defect
#print axioms shell_payment
#print axioms double_micro_margin
#print axioms nested_fee
#print axioms linked_diameter
#print axioms geometry_floors
end NovemberSupportedWindowInverse
