import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace D06Singlet138

/-- A Casoratian increment for a forced three-term difference, no divisions at ties. -/
theorem casoratian {R : Type*} [CommRing R] (c a b x y z : R) :
    b*(x-2*c*y+z) = (b*x-a*y)-((2*c*b-a)*y-b*z) := by ring

/-- Endpoint signs and clocks in the finite Green formula. -/
theorem telescope {R : Type*} [CommRing R] (g w : ℕ → R) (c : R)
    (hw : ∀ n, w (n+2) = 2*c*w (n+1) - w n) (t : ℕ) :
    ∑ n ∈ Finset.range t, w (n+1)*(g n-2*c*g (n+1)+g (n+2)) =
    (w 1*g 0-w 0*g 1) - (w (t+1)*g t-w t*g (t+1)) := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show n+1+1=n+2 by rfl, hw]
    ring

/-- Scalar interior factor with q_i=u*v, q_j=u/v and 2c=v+v^-1. -/
theorem interior {R : Type*} [CommRing R] (u v vi : R) (h : v*vi=1) :
    (1-u*v)*(1-u*vi) = 1 - (v+vi)*u + u^2 := by
  calc
    _ = 1-(v+vi)*u+u^2*(v*vi) := by ring
    _ = _ := by rw [h]; ring

/-- CAR's zero raw strict matrix entry gives the *opposite* sign. -/
theorem flip_sign {R : Type*} [CommRing R] (g₀ g₁ f e : R)
    (hc : g₀=0) (hd : 4*f=(g₀-g₁)-e) : -g₁=4*f+e := by
  rw [hd,hc]
  ring

theorem flat_electric {R : Type*} [CommRing R] (s : R) :
    2*(2*(s+1)-1)-(2*s-1)=2*(s+2)-1 := by ring

theorem flat_flip {R : Type*} [CommRing R] : (2: R)*1-1=1 := by ring

/-- Finite deep-tail geometric denominator residual, no division. -/
theorem deep_poly {R : Type*} [CommRing R] (u θ : R) (n : ℕ) :
    (1-θ*u)*(∑ k ∈ Finset.range n, (θ*u)^k)*u =
    (1-(θ*u)^n)*u := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, add_mul, ih, pow_succ]
    ring

#print axioms deep_poly
#print axioms casoratian
#print axioms telescope
#print axioms interior
#print axioms flip_sign
#print axioms flat_electric
#print axioms flat_flip
end D06Singlet138
