import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace FlatWardHarmonicC2

/-- Block scalar scaling: low-mode change U=Z/sqrt(p), p=t².
The physical matrix and Gaussian convergence are separate analytic arguments. -/
theorem scaled_hessian_cross (A B C D T Z t : ℝ) (ht : t ≠ 0) :
    (A+t^2*B)*T^2 + 2*t^2*C*T*(Z/t) + t^2*D*(Z/t)^2
      = (A+t^2*B)*T^2 + 2*t*C*T*Z + D*Z^2 := by
  field_simp
  <;> ring

/-- Inverse-power counting in sqrt(p) for pin cubic/quad/quint terms. -/
theorem pin_cubic_power (lo : ℕ) (h : lo ≤ 3) : lo ≤ 2+1 := h

theorem pin_quartic_power (lo : ℕ) (h : lo ≤ 4) : lo ≤ 2+2 := h

/-- The normalized covariance of independent harmonic and transverse
polynomials vanishes once their moment factorization is established. -/
theorem independent_covariance (mT mH mTH : ℝ) (h : mTH = mT*mH) :
    mTH-mT*mH = 0 := by rw [h]; ring

/-- Scalar strict sign consequence of the actual accretive matrix trace
estimate, given its positive quadratic form lower and nonzero moment. -/
theorem trace_strict_negative {ι : Type*} (S : Finset ι) (t q : ι → ℝ)
    (γ : ℝ) (hg : 0 < γ) (hq : 0 < ∑ i ∈ S, q i)
    (hb : ∀ i ∈ S, t i ≤ -γ*q i) :
    (∑ i ∈ S, t i) < 0 := by
  have h1 : (∑ i ∈ S, t i) ≤ ∑ i ∈ S, -γ*q i :=
    Finset.sum_le_sum hb
  rw [← Finset.mul_sum] at h1
  exact lt_of_le_of_lt h1 (by nlinarith)

#print axioms scaled_hessian_cross
#print axioms pin_cubic_power
#print axioms pin_quartic_power
#print axioms independent_covariance
#print axioms trace_strict_negative
end FlatWardHarmonicC2
