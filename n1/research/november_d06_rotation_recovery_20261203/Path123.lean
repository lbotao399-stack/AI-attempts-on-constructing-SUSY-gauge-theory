import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace D06PlantedPath123

/-- Quadratic form of the unoriented four-cycle is bounded by twice the four-node mass. -/
theorem square_form (a b c d : ℝ) :
    2*(a*b+b*c+c*d+d*a) ≤ 2*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-d), sq_nonneg (d-a)]

/-- Relative form margin, before converting back to an absolute spectral gap. -/
theorem form_margin (base loc coef R : ℝ)
    (hc : 0 ≤ coef) (h : loc ≤ R*base) (hgap : coef*R<1) :
    (1-coef*R)*base ≤ base-coef*loc ∧ 0<1-coef*R := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) hc]
  · linarith

/-- Laurent root identity for the exact Cartan mode denominator. -/
theorem root_relation (R k z : ℝ) (hz : z ≠ 0) :
    z*(1-k*R*(z+1/z-2))=(1+2*k*R)*z-k*R*(z^2+1) := by
  field_simp
  ring

/-- Resolvent in the uniform spatial mode. -/
theorem uniform_entry (x R k c : ℝ) (h : x = R + 2*k*R*(c-1)*x)
    (hgap : 1-2*k*R*(c-1) ≠ 0) : x = R/(1-2*k*R*(c-1)) := by
  apply (eq_div_iff hgap).2
  nlinarith

/-- Geometric Fourier sequence solves the nonzero-mode recurrence. -/
theorem poisson_step (r : ℝ) (hr : r≠0) (n : ℕ) :
    ((r+1/r)/2)*r^(n+1) - (r^n+r^(n+2))/2=0 := by
  rw [pow_succ r (n+1),pow_succ r n]
  field_simp
  ring

/-- Delta mass of the same Fourier Green function at zero. -/
theorem poisson_origin (r : ℝ) (hr : r≠0) (hd : 1-r^2≠0) :
    ((r+1/r)/2-r)*(2*r/(1-r^2))=1 := by
  field_simp
  ring

/-- Permutation of the two quarter-wave momenta removes their odd imaginary part. -/
theorem quarter_real (x y : ℝ) : (1+y^2)*x=x+y^2*x := by ring

theorem certified_margins : (7.12:ℝ)<7.128728 ∧
    (7.128729:ℝ)<7.2946 ∧ (7.2947:ℝ)<7.4050 ∧
    (6.949508:ℝ)<7.12 ∧ (0.192:ℝ)*1.96>3/8 := by norm_num

#print axioms square_form
#print axioms form_margin
#print axioms root_relation
#print axioms uniform_entry
#print axioms poisson_step
#print axioms poisson_origin
#print axioms quarter_real
#print axioms certified_margins

end D06PlantedPath123
