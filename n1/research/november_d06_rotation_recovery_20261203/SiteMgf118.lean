import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Algebraic, trace-word and elementary moment constants; does not
axiomatize or formally prove the analytical site-spin theorem. -/
namespace D06R118SiteMgf

theorem two_marked_cuts {M : Type*} [Monoid M] (k C R : M)
    (h : R*k=k*R) :
    (k*C*k)*R*(k*C*k)*R*(k*C*k) =
    k*C*((k*k)*R)*C*((k*k)*R)*C*k := by
  have t : k*R*k=k*k*R := by
    rw [mul_assoc, h, ←mul_assoc]
  calc
    _ = k*C*(k*R*k)*C*(k*R*k)*C*k := by simp only [mul_assoc]
    _ = _ := by rw [t]

theorem remaining_site_not_erased {M : Type*} [Monoid M] (A B C : M) :
    A*B*C = A*(B*C) := mul_assoc A B C

theorem Gaussian_ratio_on_left {M : Type*} [Monoid M]
    (Z J Ji F : M) (h : Ji*J=1) :
    Z*F=(Z*Ji)*(J*F) := by
  calc
    _ = Z*(Ji*J)*F := by rw [h]; simp
    _ = _ := by simp only [mul_assoc]

theorem norm_price_composition (e f h p q : ℝ)
    (hp : 0 ≤ p) (h1 : e ≤ p*f) (h2 : f ≤ q*h) :
    e ≤ p*q*h := by
  calc
    _ ≤ p*(q*h) := le_trans h1 (mul_le_mul_of_nonneg_left h2 hp)
    _ = _ := by ring

theorem spinor_direction_real_trace (a b u v : ℝ) :
    (a*(u+v) + b*(u-v))/2 = ((a+b)/2)*u+((a-b)/2)*v := by ring

theorem plaquette_chord_square (s t u v : ℝ) :
    (s+t+u+v)^2 ≤ 4*(s^2+t^2+u^2+v^2) := by
  nlinarith [sq_nonneg (s-t), sq_nonneg (s-u), sq_nonneg (s-v),
             sq_nonneg (t-u), sq_nonneg (t-v), sq_nonneg (u-v)]

theorem one_spin_term (g w v p c : ℝ) (hc : 0 < c)
    (h : c*g ≤ w) (u : 0 ≤ p) (hv : p*w ≤ v) :
    p*g ≤ v/c := by
  apply (le_div_iff₀ hc).mpr
  calc
    p*g*c = p*(c*g) := by ring
    _ ≤ p*w := mul_le_mul_of_nonneg_left h u
    _ ≤ v := hv

theorem sign_pair_second (x y : ℝ) :
    ((x+y)^2+(x-y)^2)/2 = x^2+y^2 := by ring

#print axioms two_marked_cuts
#print axioms remaining_site_not_erased
#print axioms Gaussian_ratio_on_left
#print axioms norm_price_composition
#print axioms spinor_direction_real_trace
#print axioms plaquette_chord_square
#print axioms one_spin_term
#print axioms sign_pair_second
end D06R118SiteMgf
