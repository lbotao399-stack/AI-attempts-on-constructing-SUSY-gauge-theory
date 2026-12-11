import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace D06DenseDiffusion155

/-- Finite moment transfer: normalized polynomials of a finite propagation degree. -/
theorem localMoment {n : ℕ} (a b : ℕ → ℝ) (c : ℝ)
    (h : ∀ k ∈ Finset.range n, b k = c)
    (h1 : (∑ k ∈ Finset.range n, a k) = 1) :
    (∑ k ∈ Finset.range n, a k * b k) = c := by
  calc
    _ = ∑ k ∈ Finset.range n, a k * c := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [h k hk]
    _ = (∑ k ∈ Finset.range n, a k) * c := by rw [Finset.sum_mul]
    _ = c := by rw [h1, one_mul]

/-- Scalar Dirichlet cost of smoothing a nonnegative contraction. -/
theorem heatEnergy (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) :
    ((n : ℝ)+1)*(1-x)*x^n ≤ 1-x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : 0 ≤ ((n:ℝ)+1)*(1-x)*x^n := by positivity
    have hmul := mul_nonneg hc (sub_nonneg.mpr h1)
    simp only [Nat.cast_succ, pow_succ] at ih ⊢
    nlinarith

/-- The source-side Cauchy estimate after the grouped Bochner comparison. -/
theorem groupedVariance (v e c : ℝ) (hec : 0 ≤ c*e)
    (hsquare : v^2 ≤ e*(c*v)) : v ≤ c*e := by
  by_contra bad
  have hbad : c*e < v := lt_of_not_ge bad
  have hp : 0 < v := lt_of_le_of_lt hec hbad
  nlinarith [mul_pos hp (sub_pos.mpr hbad)]

/-- A positive input-normalized cost never gives an unqualified output-relative bound. -/
theorem relativeCost (e input output α ρ : ℝ) (hρ : 0<ρ)
    (hα : 0≤α) (h : e≤α*input) (retain : ρ*input≤output) :
    ρ*e≤α*output := by
  have h1 := mul_le_mul_of_nonneg_left h (le_of_lt hρ)
  have h2 := mul_le_mul_of_nonneg_left retain hα
  nlinarith

/-- Pythagorean high-sector loss has a single delta, not its square root. -/
theorem spectralTail {ι : Type*} (S : Finset ι) (δ : ℝ) (eval w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hgap : ∀ i ∈ S, δ ≤ 1 - eval i) :
    δ * (∑ i ∈ S, w i) ≤ ∑ i ∈ S, (1-eval i) * w i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hgap i hi) (hw i hi)

/-- Overall exponent from a^{-2} B^8 L^{-2}: B=a^{1/5}, L=a^{-11/10}. -/
theorem growingBandExponent :
    -(2:ℚ) + 8*(1/5) + 2*(11/10) = 9/5 := by norm_num

#print axioms spectralTail
#print axioms growingBandExponent
#print axioms localMoment
#print axioms heatEnergy
#print axioms groupedVariance
#print axioms relativeCost
end D06DenseDiffusion155
