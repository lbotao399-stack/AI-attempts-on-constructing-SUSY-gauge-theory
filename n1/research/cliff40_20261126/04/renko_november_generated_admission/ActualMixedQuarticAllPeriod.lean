import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace ActualMixedQuarticAllPeriod

theorem mixed_resolvent_split {R : Type*} [Ring R] (r r0 m m0 q q0 : R)
    (h : r-r0 = -r*(m-m0)*r0) :
    r*q-r0*q0 = r*(q-q0)-r*(m-m0)*(r0*q0) := by
  calc
    r*q-r0*q0 = r*(q-q0)+(r-r0)*q0 := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

theorem safe_schur_split {R : Type*} [Ring R] (q q0 a a0 : R) :
    q*a-q0*a0 = q*(a-a0)+(q-q0)*a0 := by noncomm_ring

theorem product_split {R : Type*} [Ring R] (x x0 y y0 : R) :
    x*y-x0*y0=(x-x0)*y+x0*(y-y0) := by noncomm_ring

theorem centered_square (x a μ : ℝ) :
    (x-a)^2=(x-μ)^2+2*(x-μ)*(μ-a)+(μ-a)^2 := by ring

theorem summed_error (s cT cK h cH eCov eProd qerr : ℝ)
    (hc : eCov ≤ 3*cT*cK*s^2)
    (hp : eProd ≤ 12*h*cH*s)
    (he : 3*qerr ≤ eCov+eProd) :
    qerr ≤ cT*cK*s^2+4*h*cH*s := by linarith only [hc,hp,he]

theorem lower_from_error (q q0 b2 err : ℝ)
    (h0 : b2/3 ≤ |q0|) (h1 : |q-q0| ≤ err) (h2 : err ≤ b2/6) :
    b2/6 ≤ |q| := by
  have h : |q0| ≤ |q|+|q-q0| := calc
    |q0| = |(q0-q)+q| := by congr 1; ring
    _ ≤ |q0-q|+|q| := abs_add_le _ _
    _ = |q|+|q-q0| := by rw [abs_sub_comm q0 q, add_comm]
  linarith

theorem color_sum_lower (a b c d : ℝ) (ha : d ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    d ≤ a+b+c := by linarith

#print axioms color_sum_lower
#print axioms mixed_resolvent_split
#print axioms safe_schur_split
#print axioms product_split
#print axioms centered_square
#print axioms summed_error
#print axioms lower_from_error
end ActualMixedQuarticAllPeriod
