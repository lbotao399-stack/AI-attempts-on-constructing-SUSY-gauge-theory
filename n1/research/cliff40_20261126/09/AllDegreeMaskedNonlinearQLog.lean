import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/- Finite algebra for the actual normalized covariance truncation.
External matrix inverse/Pfaffian branch, actual native word price,
weak-path saddle and conditional law are written analytic arguments. -/
namespace AllDegreeMaskedNonlinearQLog
open scoped BigOperators

section Ring
variable {R : Type*} [Ring R]

/-- Inserted full covariance update, no compressed covariance inverse. -/
theorem covariance_update_left (a g d n : R)
    (_hag : a*g=1) (hga : g*a=1) (h : (1+a*d)*n=1) :
    (g+d)*(n*a)=1 := by
  calc
    _ = g*((1+a*d)*n)*a + (1-g*a)*d*n*a := by noncomm_ring
    _ = 1 := by rw [h,hga]; simp [hga]

theorem covariance_update_right (a g d n : R)
    (hag : a*g=1) (h : n*(1+a*d)=1) :
    (n*a)*(g+d)=1 := by
  calc
    _ = n*(1+a*d)+n*(a*g-1) := by noncomm_ring
    _ = 1 := by rw [h,hag]; noncomm_ring

/-- Slot update difference. N=(I+A_SS Δ)^−1, in full corner form.
The rectangular formula is the same product with actual insertion maps. -/
theorem precision_difference (a d n : R) (h : (1+a*d)*n=1) :
    n*a-a = -(a*d*n*a) := by
  have hh : n+a*d*n=1 := by
    calc
      _ = (1+a*d)*n := by noncomm_ring
      _ = 1 := h
  calc
    _ = (n+a*d*n-1)*a-(a*d*n*a) := by noncomm_ring
    _ = _ := by rw [hh]; noncomm_ring

/-- Rectangular Woodbury order represented by products in a full ring
with a corner insertion/projection. -/
theorem inserted_woodbury (a e d n p : R) (h : (1+p*a*e*d)*n=1) :
    (1+a*e*d*p)*(1-a*e*d*n*p)=1 := by
  calc
    _ = 1+a*e*d*(1-(1+p*a*e*d)*n)*p := by noncomm_ring
    _ = 1 := by rw [h]; noncomm_ring
end Ring

section Comm
variable {R : Type*} [CommRing R]

/-- One deterministic common reference compensation, not multiplied by g. -/
theorem relative_reset (c q f t g : R) :
    1+(q-1)+(1-g)*(c*f-q)+g*(c*t-q) =
      (1-g)*(c*f)+g*(c*t) := by ring

theorem ratio_difference (p d b db q : R) (h : q*b=p) :
    p+d-q*(b+db)=d-q*db := by
  calc
    _ = p-q*b+d-q*db := by ring
    _ = _ := by rw [h]; ring

/-- External Q mark remains shared and source-positive. -/
theorem marked_relative_factor (q qi z zref : R)
    (h : q*qi=1) (hz : zref*z=0) :
    (1-zref)*(q+z)=q*(1+qi*z-zref) := by
  calc
    _ = q+z-zref*q-zref*z := by ring
    _ = q*(1+qi*z-zref) := by rw [hz]; calc
      _ = q+z-q*zref := by ring
      _ = _ := by rw [mul_sub,mul_add,mul_one,← mul_assoc,h,one_mul]
end Comm

/-- A finite source-positive exponential can use a polynomial-in-tag-count
bound, not a volume-exponential from an unrestricted analytic exponential. -/
theorem finite_exp_monomial (x : ℝ) (hx : 0 ≤ x) (k m : ℕ) (hkm : k ≤ m) :
    x^k / (Nat.factorial k : ℝ) ≤ (1+x)^m := by
  have hfac : (1:ℝ) ≤ (Nat.factorial k:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hk : 0 ≤ x^k := pow_nonneg hx k
  have h1 : x^k/(Nat.factorial k:ℝ) ≤ x^k := by
    apply div_le_self hk hfac
  apply h1.trans
  exact (pow_le_pow_left₀ hx (by linarith : x≤1+x) k).trans
    (pow_le_pow_right₀ (by linarith : 1≤1+x) hkm)

theorem superpoly_rate_margin :
    (-3:ℝ)/2+12/100 = -138/100 ∧ (-138:ℝ)/100 < -11/10 := by norm_num

#print axioms covariance_update_left
#print axioms covariance_update_right
#print axioms precision_difference
#print axioms inserted_woodbury
#print axioms relative_reset
#print axioms ratio_difference
#print axioms marked_relative_factor
#print axioms finite_exp_monomial
#print axioms superpoly_rate_margin
end AllDegreeMaskedNonlinearQLog
