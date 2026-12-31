import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
open scoped BigOperators
namespace MaskedCovarianceSparseInverse

/-- Exact corner factorization, keeping the principal identity P instead of
the full-space identity. No commutativity of A, F, E assumed. -/
theorem corner_factor {R : Type*} [Ring R] (A F E P : R)
    (hAF : A*F=P) (hAP : A*P=A) (hPE : P*E=E) :
    A*(P+F*E)=A+E := by
  rw [mul_add, ← mul_assoc, hAF, hAP, hPE]

/-- Product of the truncated inverse and the tail must be in this order. -/
theorem corner_recover {R : Type*} [Ring R] (A F E P J : R)
    (hFA : F*A=P) (hJ : J*(P+F*E)=P) :
    (J*F)*(A+E)=P := by
  rw [mul_assoc, mul_add, hFA]
  exact hJ

theorem half_gate (k R h a : ℝ) (hh : 0≤h)
    (ha : a≤2*k*(2*R+1)^4) (hgate : 2*k*(2*R+1)^4*h≤1/2) :
    a*h≤1/2 := (mul_le_mul_of_nonneg_right ha hh).trans hgate

theorem finite_range_census (R l : ℝ) (hR : 0≤R) (hl : 0≤l) :
    (2*l*R+1)^4 ≤ ((2*R+1)*(l+1))^4 := by
  have h : 2*l*R+1 ≤ (2*R+1)*(l+1) := by nlinarith
  exact pow_le_pow_left₀ (by positivity) h 4

theorem support_radius (B c mR : ℝ) (h : mR≤B) :
    c*B+mR≤(c+1)*B := by linarith

theorem rooted_product (a b c d z : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hc : 0≤c) (hd : 0≤d) (h : z≤b*c+a*d) :
    0≤b*c+a*d ∧ z≤b*c+a*d := ⟨add_nonneg (mul_nonneg hb hc) (mul_nonneg ha hd),h⟩

/-- Closed-form positive geometric rooted reserve, used in (4),(6). -/
theorem half_denom (q p : ℝ) (_hq : 0≤q) (hq2 : q≤1/2) (hp : 0≤p) :
    p/(1-q)≤2*p := by
  have hd : 0<1-q := by linarith
  apply (div_le_iff₀ hd).2
  nlinarith [mul_nonneg hp (show 0≤1-2*q by linarith)]

#print axioms corner_factor
#print axioms corner_recover
#print axioms half_gate
#print axioms finite_range_census
#print axioms support_radius
#print axioms rooted_product
#print axioms half_denom
end MaskedCovarianceSparseInverse
