import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace D06R122TemporalReview

/-- Ordered resolvent identity; e.g. all maps embedded as blocks on the sum spaces. -/
theorem resolvent_mul {R : Type*} [Ring R] (z b u v h : R)
    (hZ : z*b=1) (hH : h-v*b*u*h=1) :
    (z-u*v)*(b+b*u*h*v*b)=1 := by
  calc
    _ = z*b+z*b*u*h*v*b-u*v*b-u*v*b*u*h*v*b := by noncomm_ring
    _ = 1+u*(h-v*b*u*h-1)*v*b := by rw [hZ]; noncomm_ring
    _ = 1 := by rw [hH]; simp

theorem scalar_margin (q : ℝ) :
    1+5*q^2-6*q=(1-q)*(1-5*q) := by ring

theorem geometric_constants :
    let q : ℝ := 13669/100000; let a : ℝ := q/(1+5*q^2);
    0<6*a ∧ 6*a<1 ∧ q/(1-q^2)*(1+q)^2/(1+5*q^2)*(6*a)^77/(1-6*a)<16/10^11 := by norm_num

theorem square_fugacity_order : (694/100:ℝ)<69495078/10000000 ∧
    (69495078/10000000:ℝ)<69495080/10000000 ∧ (69495080/10000000:ℝ)<696/100 := by norm_num

theorem modulo_power (u c : ℝ) (n : ℕ) :
    (u*c)^n = u^n*c^n := by rw [mul_pow]

#print axioms resolvent_mul
#print axioms scalar_margin
#print axioms geometric_constants
#print axioms square_fugacity_order
#print axioms modulo_power
end D06R122TemporalReview
