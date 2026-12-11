import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace D06QuotientClock140
open scoped BigOperators

/-- Conditional mean in a finite positive fiber, with the actual total
normalization. This is the scalar algebra of the Hilbert projection. -/
theorem split_error {ι : Type*} (s : Finset ι) (p u : ι → ℝ) (m d : ℝ)
    (hp : ∑ i ∈ s, p i = 1)
    (hm : ∑ i ∈ s, p i * u i = m) :
    ∑ i ∈ s, p i * (u i - d)^2 =
      (∑ i ∈ s, p i * (u i - m)^2) + (m-d)^2 := by
  have h (a : ℝ) :
      ∑ i ∈ s, p i * (u i - a)^2 =
        (∑ i ∈ s, p i * u i^2) - 2*a*m + a^2 := by
    calc
      _ = (∑ i ∈ s, p i*u i^2) - (∑ i ∈ s, 2*a*(p i*u i)) +
          ∑ i ∈ s, a^2*p i := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hm, hp]
        ring
  rw [h d,h m]
  ring

/-- Entropy of a common-noise process uses the actual stationary
drift discrepancy; its root enters the bounded path price. -/
theorem squared_path_price (t v e p : ℝ) (hp : p^2 ≤ t*v*e/4) :
    (2*p)^2 ≤ t*v*e := by nlinarith only [hp]

theorem fixed_calendar_power (n : ℝ) (hn : 0 < n) :
    n^6 * n * n^2 / n^12 = 1/n^3 := by
  field_simp

theorem quartic_guard (a r : ℝ) (ha : 0 < a) (hr : 0 ≤ r)
    (h : a*r ≤ 1) : a^8*r^8 ≤ 1 := by
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg ha.le hr) h

/-- Lifted diffusion covariance uses the heat stop on the same scalar
reference rather than an independent sign law. Finite weight envelope. -/
theorem stopped_heat_envelope (t l u : ℝ) (ht : 0 ≤ t) (hlu : l ≤ u) :
    Real.exp (-t*u) ≤ Real.exp (-t*l) := by
  apply Real.exp_le_exp.mpr
  simpa [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left hlu ht)

/-- A centered likelihood weight is tested once against the same reference
path, rather than dividing the error of two separate total-variation tests. -/
theorem centered_response {ι : Type*} (I : Finset ι) (p r g : ι → ℝ) (e : ℝ) :
    ((∑ i ∈ I, p i*r i*g i) - (∑ i ∈ I, p i*g i))/e =
      ∑ i ∈ I, p i*((r i-1)/e)*g i := by
  rw [← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [div_eq_mul_inv]
  ring

#print axioms centered_response
#print axioms split_error
#print axioms squared_path_price
#print axioms fixed_calendar_power
#print axioms quartic_guard
#print axioms stopped_heat_envelope
end D06QuotientClock140
