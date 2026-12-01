import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
namespace FiniteRangeScalarReference

theorem chord_correction (l r d : ℝ)
    (hl0 : -1 ≤ l) (_hl1 : l ≤ 0) (hr0 : -1 ≤ r) (hr1 : r ≤ 0)
    (hd : 0 ≤ d) :
    (l-r)^2+l*r*d ≤ (l-r)^2+d := by
  have h1 : (-l)*(-r) ≤ (1:ℝ)*1 :=
    mul_le_mul (by linarith) (by linarith) (by linarith) zero_le_one
  have h2 : l*r ≤ 1 := by nlinarith only [h1]
  have h3 := mul_le_mul_of_nonneg_right h2 hd
  linarith

theorem local_pythagoras {ι : Type*} (I : Finset ι)
    (w s m f : ι → ℝ)
    (horth : (∑ i ∈ I, w i*(s i-m i)*(m i-f i)) = 0) :
    (∑ i ∈ I,w i*(s i-f i)^2) =
      (∑ i ∈ I,w i*(s i-m i)^2) + (∑ i ∈ I,w i*(m i-f i)^2) := by
  calc
    _ = ∑ i ∈ I, (w i*(s i-m i)^2+w i*(m i-f i)^2+
        2*(w i*(s i-m i)*(m i-f i))) := by
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, horth]
      ring

theorem nested_information (It IF IH residual extra : ℝ)
    (hIF : IF ≤ It) (hextra : 0 ≤ extra)
    (h : residual = It-IH+extra) :
    IF-IH ≤ residual := by linarith

theorem resistor_drop_positive (v ell R : ℝ)
    (hv : v ≠ 0) (hden : 0 < ell+R) :
    0 < v^2/(ell+R) := div_pos (sq_pos_of_ne_zero hv) hden

theorem exact_linearization (c x : ℝ) (h : c+x ≠ 0) :
    c^2/(c+x) = c-x+x^2/(c+x) := by
  field_simp; ring

theorem positive_threshold (cH cF p D : ℝ)
    (hc : 0 < cF) (hp : 0 ≤ p) (hD : 0 < D)
    (_hgap : cH < cF) (hsmall : p ≤ (cF-cH)/(2*D)) :
    (cF-cH)/2 ≤ cF^2/(cF+p*D)-cH := by
  have hx := mul_nonneg hp hD.le
  have hc' : 0 < cF+p*D := by linarith
  have hbudget := (le_div_iff₀ (by positivity : 0 < 2*D)).1 hsmall
  rw [exact_linearization cF (p*D) hc'.ne']
  have hr : 0 ≤ (p*D)^2/(cF+p*D) := by positivity
  nlinarith only [hbudget,hr]

theorem ward_information_lower (t c x I V : ℝ)
    (ht : 0 < t) (hc : 0 < c+x) (hI : 0 ≤ I)
    (hCS : c^2 ≤ I*V) (hV : V ≤ (c+x)/t) :
    c^2/(c+x) ≤ I/t := by
  apply (div_le_div_iff₀ hc ht).2
  have h1 := mul_le_mul_of_nonneg_left hV hI
  have h2 := hCS.trans h1
  have h3 : c^2 ≤ (I*(c+x))/t := by
    simpa only [mul_div_assoc] using h2
  exact (le_div_iff₀ ht).1 h3

#print axioms chord_correction
#print axioms local_pythagoras
#print axioms nested_information
#print axioms resistor_drop_positive
#print axioms exact_linearization
#print axioms positive_threshold
#print axioms ward_information_lower
end FiniteRangeScalarReference
