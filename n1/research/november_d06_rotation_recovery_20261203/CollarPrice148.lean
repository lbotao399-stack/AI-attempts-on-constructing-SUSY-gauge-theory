import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace D06CollarPrice148

/-- Orthogonality of a centered block residual to any exterior-only mark,
written as its finite conditional disintegration. No independence is used. -/
theorem exterior_innovation {ι κ : Type*} (shell : Finset ι) (inside : Finset κ)
    (p : ι → κ → ℝ) (y : ι → κ → ℝ) (predict exterior : ι → ℝ)
    (hm : ∀ s∈shell, (∑ i∈inside, p s i*(y s i-predict s))=0) :
    ∑ s∈shell, (∑ i∈inside, p s i*(y s i-predict s)*exterior s) = 0 := by
  apply Finset.sum_eq_zero
  intro s hs
  rw [← Finset.sum_mul, hm s hs, zero_mul]

/-- Finite Fourier row bound used only on the static centered innovation.
The cosines have modulus at most one and no spatial mixing or positivity
of the individual covariances or characters is asserted. -/
theorem static_spectrum {ι : Type*} (roster : Finset ι) (cov phase : ι → ℝ)
    (cost : ℝ) (hc : ∀ x∈roster, |cov x|≤cost)
    (hp : ∀ x∈roster, |phase x|≤1) :
    |∑ x∈roster, phase x*cov x|≤roster.card*cost := by
  calc
    _ ≤ ∑ x∈roster, |phase x*cov x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _∈roster, cost := by
      apply Finset.sum_le_sum; intro x hx
      rw [abs_mul]
      calc
        _ ≤ 1*|cov x| := mul_le_mul_of_nonneg_right (hp x hx) (abs_nonneg _)
        _ ≤ _ := by simpa using hc x hx
    _ = _ := by simp

/-- Bound a possible mixed term only inside a positive squared weighted reading;
it does not say that its unweighted covariance is negligible. -/
theorem predictor_price (i p mixed v : ℝ)
    (hdecomp : v=i^2+2 * mixed +p^2) (hmix : mixed ≤ i * p) :
    v≤2*i^2+2*p^2 := by nlinarith [sq_nonneg (i-p)]

#print axioms exterior_innovation
#print axioms static_spectrum
#print axioms predictor_price
end D06CollarPrice148
