import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Finite even-algebra support for exact single-Q nonlinear local carrier.
The physical compact law, holomorphic chart and complete word/root
requirements are the separate analytic proofs. -/
namespace AllDegreeNonlinearQCarrier
open scoped BigOperators

section Ring
variable {R : Type*} [CommRing R]

/-- θU in the even subring is square-zero because θ is shared. -/
theorem marked_inverse (q qi z : R) (h : q*qi=1) (hz : z*z=0) :
    (q+z)*(qi-qi^2*z)=1 := by
  calc
    _ = q*qi+(1-q*qi)*qi*z-qi^2*(z*z) := by ring
    _ = 1 := by rw [h,hz]; ring

theorem marked_factor (q qi z : R) (h : q*qi=1) :
    q*(1+qi*z)=q+z := by
  calc
    _ = q+(q*qi)*z := by ring
    _ = _ := by rw [h,one_mul]

/-- Full marked leading compensation must keep −θU₀Q, not merely −θU₀. -/
theorem marked_leading (q z z0 : R) (h : z0*z=0) :
    (1-z0)*(q+z)=q+(z-z0*q) := by
  calc
    _ = q+(z-z0*q)-z0*z := by ring
    _ = _ := by rw [h,sub_zero]

/-- The nilpotent even increment has no two-mark cross terms. -/
theorem sqzero_power (x z : R) (hz : z*z=0) (n : ℕ) :
    (x+z)^(n+1)=x^(n+1)+(n+1:R)*x^n*z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (x+z) (n+1), ih]
    push_cast
    rw [pow_succ x (n+1), pow_succ x n]
    calc
      _ = x^n*x*x+((n:R)+1+1)*x^n*x*z+((n:R)+1)*x^n*(z*z) := by ring
      _ = _ := by rw [hz]; ring

/-- Exact second marked quotient coefficient, P(0)=1. -/
theorem second_quotient (v0 v1 v2 p1 p2 : R) :
    (v2-v1*p1+v0*(p1^2-p2))+(v1-v0*p1)*p1+v0*p2=v2 := by ring

theorem first_quotient (v0 v1 p1 : R) :
    (v1-v0*p1)+v0*p1=v1 := by ring

/-- Marked scalar-body restoration identity without assuming P₀=1. -/
theorem restoration (P Q P0 d d0 : R) (h : Q*P0=P) :
    (P+d)-Q*(P0+d0)=d-Q*d0 := by
  calc
    _ = P-Q*P0+d-Q*d0 := by ring
    _ = _ := by rw [h]; ring
end Ring

/-- Second marked log ratio equals two binary and one ternary cumulants. -/
theorem marked_second_cumulant (c0 c1 c2 p1 p2 p11 c01 c11 c02 c011 : ℝ) :
    (c2+c11+c02+c011/2)-(c1+c01)*p1+c0*(p1^2-(p2+p11/2))
    =
    c2+(c11-c1*p1)+(c02-c0*p2)+
      (c011-c0*p11-2*c01*p1+2*c0*p1^2)/2 := by ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Uniform first/second Gaussian moments pay the SUM of lead
polynomial coefficient norms rather than its supremum on R cube. -/
theorem moment_price (w μ : ι → ℝ) (C : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, μ i ≤ C) :
    (∑ i, w i*μ i) ≤ C*(∑ i, w i) := by
  calc
    _ ≤ ∑ i, w i*C := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hm i) (hw i)
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem quadratic_moment_price (w μ : ι → κ → ℝ) (C : ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hm : ∀ i j, μ i j ≤ C) :
    (∑ i, ∑ j, w i j*μ i j) ≤ C*(∑ i, ∑ j, w i j) := by
  calc
    _ ≤ ∑ i, C*(∑ j, w i j) := Finset.sum_le_sum fun i _ =>
        moment_price (w i) (μ i) C (hw i) (hm i)
    _ = _ := by rw [Finset.mul_sum]

omit [Fintype ι] [Fintype κ] in
theorem normalized_quadratic_shift (ma mb da db c : ℝ) :
    ma*mb+ma*db+da*mb+da*db+c=(ma+da)*(mb+db)+c := by ring

omit [Fintype ι] [Fintype κ] in
theorem tail_geometric (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1/2) :
    x^3/(1-x) ≤ 2*x^3 := by
  apply (div_le_iff₀ (by linarith : 0 < 1-x)).2
  have h0 : 0 ≤ x^3 := by positivity
  have hh := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 2*(1-x) by linarith) h0
  nlinarith

#print axioms marked_inverse
#print axioms marked_factor
#print axioms marked_leading
#print axioms sqzero_power
#print axioms second_quotient
#print axioms first_quotient
#print axioms restoration
#print axioms marked_second_cumulant
#print axioms moment_price
#print axioms quadratic_moment_price
#print axioms normalized_quadratic_shift
#print axioms tail_geometric
end AllDegreeNonlinearQCarrier
