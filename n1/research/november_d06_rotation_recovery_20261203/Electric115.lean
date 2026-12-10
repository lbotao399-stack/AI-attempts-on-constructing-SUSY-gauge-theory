import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! D06 R115. Finite repeated-face multiplier and positive residual estimates.
The saddle expansion and original Wilson thermal transfer are not axiomatized. -/
open scoped BigOperators
namespace D06R115Electric

theorem radial_series_coefficient (n k : ℝ) :
    (n+2*k-1)*(n+2*k-2)+3*(n+2*k-1)-(n^2-1)=4*k*(n+k) := by ring

theorem trace_collision (β R l l1 l2 b bp : ℝ)
    (hl : l ≠ 0) (hβ : β ≠ 0)
    (h1 : l1 = l*b)
    (h2 : l2 = l*(b^2+bp))
    (hode : β^2*l2+3*β*l1-(β^2+4*R)*l=0) :
    β^2*bp=β^2+4*R-3*β*b-β^2*b^2 := by
  rw [h1,h2] at hode
  have h : l*(β^2*bp-(β^2+4*R-3*β*b-β^2*b^2))=0 := by
    calc
      _ = β^2*(l*(b^2+bp))+3*β*(l*b)-(β^2+4*R)*l := by ring
      _ = 0 := hode
  have hz := (mul_eq_zero.mp h).resolve_left hl
  have _ : β^2 ≠ 0 := pow_ne_zero _ hβ
  linarith

theorem leading_saddle_correction (a u : ℝ)
    (ha : a ≠ 0) (hsq : a^2 = 1+u^2) :
    -1/2 + u^2/(2*a^2) - 1 = -1 - 1/(2*a^2) := by
  field_simp
  nlinarith

theorem weighted_residual_split (S : Finset ι) (w b p r : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (he : ∀ i ∈ S, b i = p i+r i) :
    ∑ i ∈ S, w i*(b i)^2 ≤
       2*(∑ i ∈ S, w i*(p i)^2)+2*(∑ i ∈ S, w i*(r i)^2) := by
  calc
    ∑ i ∈ S, w i*(b i)^2 ≤ ∑ i ∈ S, (2*(w i*(p i)^2)+2*(w i*(r i)^2)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [he i hi]
      have h : (p i+r i)^2 ≤ 2*(p i)^2+2*(r i)^2 := by
        nlinarith [sq_nonneg (p i-r i)]
      have h' := mul_le_mul_of_nonneg_left h (hw i hi)
      nlinarith only [h',show w i*(2*(p i)^2+2*(r i)^2)=2*(w i*(p i)^2)+2*(w i*(r i)^2) by ring]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem masked_moment_tail (S T : Finset ι) (hT : T ⊆ S)
    (w m : ι → ℝ) (ρ : ℝ) (d k : ℕ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hm : ∀ i ∈ S, 0 ≤ m i)
    (hρ : 0 < ρ) (hmask : ∀ i ∈ T, ρ ≤ m i) :
    ρ^k*(∑ i ∈ T, w i*(m i)^d) ≤ ∑ i ∈ S, w i*(m i)^(d+k) := by
  rw [Finset.mul_sum]
  calc
    ∑ i ∈ T, ρ^k*(w i*(m i)^d) ≤ ∑ i ∈ T, w i*(m i)^(d+k) := by
      apply Finset.sum_le_sum
      intro i hi
      have hp := pow_le_pow_left₀ hρ.le (hmask i hi) k
      have h := mul_le_mul_of_nonneg_right hp (mul_nonneg (hw i (hT hi)) (pow_nonneg (hm i (hT hi)) d))
      rw [pow_add]
      nlinarith only [h,show (m i)^k*(w i*(m i)^d)=w i*((m i)^d*(m i)^k) by ring]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hT
               (fun i hi _ => mul_nonneg (hw i hi) (pow_nonneg (hm i hi) _))

theorem physical_price_with_residual (W P E : ℝ) (hW : W ≠ 0) :
    (W^2*(W^3*P+E))/W^3 = W^2*P+E/W := by field_simp

#print axioms radial_series_coefficient
#print axioms trace_collision
#print axioms leading_saddle_correction
#print axioms weighted_residual_split
#print axioms masked_moment_tail
#print axioms physical_price_with_residual
end D06R115Electric
