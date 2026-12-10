import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite conditional and positive two-arc bookkeeping only. -/
open scoped BigOperators
namespace D06R114StressCollar

theorem exterior_residual_zero {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (w f : ι → κ → ℝ) (g B : ι → ℝ)
    (h : ∀ i ∈ s, ∑ j ∈ t, w i j * (f i j-g i) = 0) :
    ∑ i ∈ s, ∑ j ∈ t, w i j * (f i j-g i) * B i = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [← Finset.sum_mul, h i hi, zero_mul]

theorem positive_arc_mass {ι : Type*} (s : Finset ι) (w q : ι → ℝ)
    (k : ℕ) (hw : ∀ i ∈ s, 0 ≤ w i) (hq : ∀ i ∈ s, 0 ≤ q i) :
    ∑ i ∈ s, w i ≤ ∑ i ∈ s, w i*(1+(q i)^k) := by
  apply Finset.sum_le_sum
  intro i hi
  have h : 0≤w i*(q i)^k := mul_nonneg (hw i hi) (pow_nonneg (hq i hi) _)
  linarith only [show w i*(1+(q i)^k)=w i+w i*(q i)^k by ring,h]

theorem norm_square_difference (a b r : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hr : |a-b|≤r) :
    |a^2-b^2|≤(a+b)*r := by
  rw [show a^2-b^2=(a-b)*(a+b) by ring,abs_mul,abs_of_nonneg (add_nonneg ha hb)]
  nlinarith [mul_le_mul_of_nonneg_right hr (add_nonneg ha hb)]

theorem masked_square_difference (a b r w m M : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hr : |a-b| ≤ r) (hm : |m| ≤ M) :
    |m*(w*(a^2-b^2))| ≤ M*w*(a+b)*r := by
  have h0 : 0≤M := le_trans (abs_nonneg _) hm
  rw [abs_mul,abs_mul,abs_of_nonneg hw]
  calc
    |m| *(w*|a^2-b^2|) ≤ M*(w*((a+b)*r)) := by
      apply mul_le_mul hm
      · exact mul_le_mul_of_nonneg_left (norm_square_difference a b r ha hb hr) hw
      · positivity
      · exact h0
    _ = _ := by ring

#print axioms exterior_residual_zero
#print axioms positive_arc_mass
#print axioms norm_square_difference
#print axioms masked_square_difference
end D06R114StressCollar
