import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

namespace D06R128WardGauge

/-- Exact ordered telescoping remainder for the six genuine cube transports. -/
theorem cube_ordered {R : Type*} [Ring R] (a b c d e f : R) :
    a*b*c*d*e*f-1 =
      (a-1)+(b-1)+(c-1)+(d-1)+(e-1)+(f-1)
      +(a-1)*(b-1)+(a*b-1)*(c-1)+(a*b*c-1)*(d-1)
      +(a*b*c*d-1)*(e-1)+(a*b*c*d*e-1)*(f-1) := by noncomm_ring

theorem cube_identity {R : Type*} [Ring R] (a b c d e f : R)
    (h : a*b*c*d*e*f=1) :
    (a-1)+(b-1)+(c-1)+(d-1)+(e-1)+(f-1) =
      -((a-1)*(b-1)+(a*b-1)*(c-1)+(a*b*c-1)*(d-1)
      +(a*b*c*d-1)*(e-1)+(a*b*c*d*e-1)*(f-1)) := by
  have z := cube_ordered a b c d e f
  rw [h,sub_self] at z
  calc
    _ = (0 : R)-((a-1)*(b-1)+(a*b-1)*(c-1)+(a*b*c-1)*(d-1)
      +(a*b*c*d-1)*(e-1)+(a*b*c*d*e-1)*(f-1)) := by
      rw [z]; noncomm_ring
    _ = _ := by rw [zero_sub]

/-- Actual local site to bond divergence price, with the transported contractions already aligned. -/
theorem site_force_diff (a b c : ℝ) :
    -a-b = -a-c+(c-b) := by ring

/-- First true backward-difference term, not a pointwise discarded divergence. -/
theorem first_product (a a1 f old : ℝ) :
    -a*f+old = f*(a1-a)-(a1*f-old) := by ring

/-- Scalar contraction version of the unitary parallel transport second-difference price.
    x=A at one endpoint, dx=TA-A, b and bt are B at the corresponding endpoint,
    old is the same contraction transported from the earlier neighbor. -/
theorem second_product (dx b bt old : ℝ) :
    -(b*dx-old)/2 = dx*(bt-b)/2-(bt*dx-old)/2 := by ring

theorem antisym_price (S div C : ℝ) (h : S=div/2-S+C) :
    S=div/4+C/2 := by linarith

/-- Combine the local four divergences and residuals with their actual half factors. -/
theorem local_price (G L J1 A B J2 J3 J4 C grad : ℝ)
    (h1:G=L+J1) (h2:L=A+B) (h3:A=J2+J3+C/2)
    (h4:B=J4+grad/2) :
    G=J1+J2+J3+J4+(C+grad)/2 := by linarith

#print axioms cube_ordered
#print axioms cube_identity
#print axioms site_force_diff
#print axioms first_product
#print axioms second_product
#print axioms antisym_price
#print axioms local_price
end D06R128WardGauge
