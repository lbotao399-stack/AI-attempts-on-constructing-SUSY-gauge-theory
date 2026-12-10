import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
namespace D06R128WardDerivative

theorem derivative_energy {x v : ℝ} (_hx:0≤x) (hv:0≤v) (h:x^2/2≤x*v) :
    x≤2*v := by
  by_contra! hh
  have hxp : 0<x := lt_of_le_of_lt (by positivity : 0≤2*v) hh
  nlinarith [mul_pos hxp (sub_pos.mpr hh)]

theorem shifted_energy {x u v c b : ℝ} (_hcb:0<c-b)
    (hb:0<b) (h: x^2/2+(c-b)*u^2/b≤x*v) :
    2*(c-b)*u^2≤b*v^2 := by
  have h1 : (c-b)*u^2/b≤v^2/2 := by nlinarith [sq_nonneg (x-v)]
  have h2:=mul_le_mul_of_nonneg_right h1 hb.le
  have h3 : (c-b)*u^2/b*b=(c-b)*u^2 := by
    exact div_mul_cancel₀ _ (ne_of_gt hb)
  rw [h3] at h2
  linarith

/-- Original inverse correction, with no commutation of propagator factors needed. -/
theorem resolvent_identity {R : Type*} [Ring R] (A B X Y : R)
    (ha : X*A=1) (hb : B*Y=1) :
    X-Y=X*(B-A)*Y := by
  calc
    _ = (X*(B*Y)) - ((X*A)*Y) := by rw [ha,hb,mul_one,one_mul]
    _ = _ := by noncomm_ring

theorem bilinear_difference {R : Type*} [Ring R] (a b c d : R) :
    c*d-a*b=(c-a)*d+a*(d-b) := by noncomm_ring

theorem anti_source {R : Type*} [Ring R] (E A : R) :
    E*A+A*E=E*A+E*A+(A*E-E*A) := by noncomm_ring

theorem comm_shift {R : Type*} [Ring R] (S T : R) :
    (S-1)*T - T*(S-1)=S*T-T*S := by noncomm_ring

theorem path_placement {R : Type*} [Ring R] (e0 e1 e2 e3 e4 A : R) :
    (e4-e0)*A=(e1-e0)*A+(e2-e1)*A+(e3-e2)*A+(e4-e3)*A := by noncomm_ring

/-- The actual inverse term restoration has the same left derivative after subtracting the original commutator. -/
theorem ordered_derivative {R : Type*} [Ring R] (S T A : R) :
    A*S*T=A*T*S+A*(S*T-T*S) := by noncomm_ring

#print axioms derivative_energy
#print axioms shifted_energy
#print axioms resolvent_identity
#print axioms bilinear_difference
#print axioms anti_source
#print axioms comm_shift
#print axioms path_placement
#print axioms ordered_derivative
end D06R128WardDerivative
