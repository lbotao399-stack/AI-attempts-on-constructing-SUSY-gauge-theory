import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Cliff40.WardGaussianReference
open scoped BigOperators
set_option autoImplicit false

/-- Algebraic Gaussian reference compensation. E is additive-exponential;
    no inverse of a signed local weight or any differentiable mask assumption. -/
theorem compensated_factor {A : Type*} [CommRing A] (E : A → A)
    (hE : ∀ x y, E (x+y)=E x*E y) (a c w : A) :
    E a * w = E c * (E (a-c) * w) := by
  rw [← mul_assoc, ← hE]
  congr 1
  ring

/-- For a covariance regression b⋅z=c⋅z_T+r, split the variance into
    local and residual pieces. The residual normalized exponential then
    disappears under its Gaussian integral; independence is analytic. -/
theorem marginal_exponent {A : Type*} [CommRing A] (E : A → A)
    (hE : ∀ x y, E (x+y)=E x*E y) (a r c d : A) :
    E (a+r-(c+d)) = E (a-c)*E (r-d) := by
  rw [← hE]; congr 1; ring

/-- Physical Ward g=2/√β, actual Coat gStep=1/√β. -/
theorem ward_scale (s : ℝ) (hs : 0 < s) : s⁻¹/(2/s)=1/2 := by
  field_simp [ne_of_gt hs]

/-- Algebraic uniform clover Taylor remainder price after physical normalization. -/
theorem warm_remainder (s P C : ℝ) (hs : 0<s) :
    C * (P/s)^2 / (2/s) = C*P^2/(2*s) := by
  field_simp [ne_of_gt hs]

/-- Finite skew congruence: the odd source pair coefficient W is skew;
    the induced fermion quadratic coefficient is skew. Source and fermion
    signs are tested separately in the exterior fixture. -/
theorem skew_congruence {A ι κ : Type*} [CommRing A] [Fintype ι]
    (W : ι → ι → A) (D : ι → κ → A) (hW : ∀ r s, W s r = - W r s) (a b : κ) :
    (∑ r, ∑ s, W r s * D r b * D s a) = -(∑ r, ∑ s, W r s * D r a * D s b) := by
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [hW r s]
  ring

/-- All full-order Wick/Hermite pairings are charged by a single positive
    uniform envelope times their finite count, not independent events. -/
theorem finite_pairing_bound {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (c : ℝ) (ha : ∀ i, a i ≤ c) : (∑ i,a i) ≤ (Fintype.card ι : ℝ)*c := by
  calc
    _ ≤ ∑ _ : ι, c := Finset.sum_le_sum fun i _ => ha i
    _ = _ := by simp

#print axioms compensated_factor
#print axioms marginal_exponent
#print axioms ward_scale
#print axioms warm_remainder
#print axioms skew_congruence
#print axioms finite_pairing_bound
end Cliff40.WardGaussianReference
