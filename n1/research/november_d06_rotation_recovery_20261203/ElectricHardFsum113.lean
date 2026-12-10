import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite algebra of the relative site-factor electric proof: no analytic
fermionic quasi-locality, gauge constraint, or unbounded domains axiomatized. -/
namespace D06R113Electric

theorem covariant_second_derivative {R : Type*} [Ring R]
    (D Y G : R) (h : D*Y = Y*D + G*Y) :
    -(D^2)*Y = Y*(-D^2) - 2*G*D*Y + (G^2-(D*G-G*D))*Y := by
  have hs : D*(D*Y) = D*(Y*D+G*Y) := by rw [h]
  calc
    -(D^2)*Y = -(D*(D*Y)) := by noncomm_ring
    _ = -(D*(Y*D+G*Y)) := by rw [hs]
    _ = -(D*Y*D+D*G*Y) := by noncomm_ring
    _ = -((Y*D+G*Y)*D+D*G*Y) := by rw [h]
    _ = Y*(-D^2) -G*Y*D-D*G*Y := by noncomm_ring
    _ = Y*(-D^2) - 2*G*D*Y + (G^2-(D*G-G*D))*Y := by
      have hy : G*Y*D = G*D*Y-G*G*Y := by
        have h' : Y*D=D*Y-G*Y := by rw [h]; noncomm_ring
        rw [mul_assoc, h']
        noncomm_ring
      rw [hy]
      noncomm_ring

theorem split_relative_site {R : Type*} [Ring R] (L H : R) :
    -(L+H)^2 = -(L^2+H^2) - (L*H+H*L) := by noncomm_ring

theorem split_relative_adjoint {R : Type*} [Ring R] (L H : R) :
    -(-L+H)^2 = -(L^2+H^2) + (L*H+H*L) := by noncomm_ring

theorem absorb_sqrt (x y B : ℝ) (hx : 0≤x)
    (h : x≤ y+B*(Real.sqrt x+1)) :
    x≤2*y+B^2+2*B := by
  have hsq := Real.sq_sqrt hx
  nlinarith [sq_nonneg (Real.sqrt x-B)]

theorem lower_derivative_absorption (s eps : ℝ) (n : ℕ)
    (hs : 0 ≤ s) (heps : 0<eps) :
    s^n ≤ eps*s^(n+1)+(1/eps)^n := by
  have h1 : 0≤1/eps := one_div_nonneg.mpr (le_of_lt heps)
  by_cases h : s≤1/eps
  · have hp : s^n ≤ (1/eps)^n := pow_le_pow_left₀ hs h n
    have hnon : 0≤eps*s^(n+1) := mul_nonneg (le_of_lt heps) (pow_nonneg hs _)
    linarith
  · have hp : 1≤eps*s := by
      have he : 1/eps ≤ s := le_of_lt (lt_of_not_ge h)
      have hm := mul_le_mul_of_nonneg_left he (le_of_lt heps)
      calc
        1 = eps*(1/eps) := by field_simp
        _ ≤ eps*s := hm
    rw [pow_succ]
    have hp' := mul_le_mul_of_nonneg_right hp (pow_nonneg hs n)
    have hnon : 0≤(1/eps)^n := pow_nonneg h1 _
    nlinarith

theorem paired_thermal_budget (a b t : ℝ) :
    (t*a+(1-t)*b)+(t*b+(1-t)*a)=a+b := by ring

#print axioms covariant_second_derivative
#print axioms split_relative_site
#print axioms split_relative_adjoint
#print axioms absorb_sqrt
#print axioms lower_derivative_absorption
#print axioms paired_thermal_budget
end D06R113Electric
