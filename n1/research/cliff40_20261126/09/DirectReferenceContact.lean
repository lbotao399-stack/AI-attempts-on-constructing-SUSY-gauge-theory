import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace DirectReferenceContact
open scoped BigOperators

/-- Scalar Wilson inverse real contact, with cross-direction loss. -/
theorem wilson_contact (W C : ℝ) (h : 0 < W + C) :
    W / (2 * (W + C)) = 1/2 - C / (2 * (W + C)) := by
  have hn : W + C ≠ 0 := ne_of_gt h
  field_simp [hn]
  ring

/-- The actual two nonzero coarse momentum directions force the deficit,
independently of the alias and of its weight. -/
theorem cross_deficit (W C L : ℝ) (hL : 0 < L)
    (hW : 0 ≤ W) (hC : 1/(4*L^4) ≤ C) (hcap : W+C ≤ 32) :
    W/(2*(W+C)) ≤ 1/2 - 1/(256*L^4) := by
  have ht : 0 < 4*L^4 := by positivity
  have hC' : 0 < C := (one_div_pos.mpr ht).trans_le hC
  have hsum : 0 < W+C := by linarith
  rw [wilson_contact W C hsum]
  suffices h : 1/(256*L^4) ≤ C/(2*(W+C)) by linarith
  have hp : (0:ℝ) < 256*L^4 := by positivity
  have hd : (0:ℝ) < 2*(W+C) := by positivity
  apply (le_div_iff₀ hd).2
  calc
    1 / (256 * L^4) * (2 * (W+C)) ≤ 1/(256*L^4) * 64 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1/(4*L^4) := by have hn : L ≠ 0 := ne_of_gt hL; field_simp [hn]; ring
    _ ≤ C := hC

/-- All positive alias weights, not one selected alias. -/
theorem weighted_deficit {ι : Type*} [Fintype ι] (w v : ι → ℝ) (d : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hv : ∀ i, v i ≤ 1/2-d) :
    ∑ i, w i * v i ≤ 1/2-d := by
  calc
    _ ≤ ∑ i, w i * (1/2-d) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hv i) (hw i)
    _ = _ := by rw [← Finset.sum_mul, hn, one_mul]

theorem direct_gap (L d V : ℝ) (hL : 3 ≤ L) (_hd : 0 ≤ d)
    (hV : V ≤ 1/2 - d) :
    (L-3)/(2*L)+d/L ≤ 1/2 - (1/L+V/L) := by
  have hp : 0 < L := by linarith
  have hv := div_le_div_of_nonneg_right hV hp.le
  have he : 1/2-(1/L+(1/2-d)/L) = (L-3)/(2*L)+d/L := by
    field_simp [ne_of_gt hp]
    ring
  linarith

theorem repeated_gap (L d V : ℝ) (hL : 0 < L)
    (hV : V ≤ 1/2 - d) :
    d/L ≤ 1/2 - ((1-1/L)/2+V/L) := by
  have hv := div_le_div_of_nonneg_right hV hL.le
  have he : 1/2 - ((1-1/L)/2+(1/2-d)/L) = d/L := by ring
  linarith

theorem direct_contact_difference (L V : ℝ) (hL : L ≠ 0) :
    (1/L+V/L)-((1-1/L)/2+V/L) = (3-L)/(2*L) := by
  field_simp [hL]
  ring

theorem direct_large_ratio (L : ℝ) (hL : 5 ≤ L) :
    1/5 ≤ (L-3)/(2*L) := by
  apply (le_div_iff₀ (by linarith : 0 < 2*L)).2
  linarith

/-- Exact inverse-difference algebra with original matrix order. -/
theorem inverse_difference {R : Type*} [Ring R] (S T D E : R)
    (hSD : S*D=1) (hET : E*T=1) :
    S-T = S*(E-D)*T := by
  rw [mul_sub, sub_mul, hSD, one_mul, mul_assoc S E T, hET, mul_one]

theorem lower_from_inverse_norm (d X Y Z : ℝ) (hX : 0 ≤ X)
    (_hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hY' : Y ≤ 2) (hZ' : Z ≤ 2)
    (h : d ≤ Y*X*Z) : d/4 ≤ X := by
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hY' hX) hZ
  have h2 := mul_le_mul_of_nonneg_left hZ' (by positivity : 0 ≤ 2*X)
  nlinarith

theorem contact_update (L c : ℝ) (hL : 0 < L) (hc : 0 < c) :
    0 < (1+c)/L := by positivity

theorem contact_cap (L c : ℝ) (hL : 3 ≤ L) (hc : c ≤ 1/2) :
    (1+c)/L ≤ 3/(2*L) ∧ 3/(2*L) ≤ 1/2 := by
  have hLp : 0 < L := by linarith
  constructor
  · calc
      (1+c)/L ≤ (3/2)/L := div_le_div_of_nonneg_right (by linarith) hLp.le
      _ = 3/(2*L) := by field_simp [ne_of_gt hLp]
  · apply (div_le_iff₀ (by positivity : 0 < 2*L)).2
    linarith

theorem contact_stationary (L c : ℝ) (hL : 1 < L) :
    (1+c)/L = c ↔ c = 1/(L-1) := by
  have hL0 : 0 < L := by linarith
  have hLm : 0 < L-1 := sub_pos.mpr hL
  constructor
  · intro h
    apply (eq_div_iff (ne_of_gt hLm)).2
    have hp := (div_eq_iff (ne_of_gt hL0)).1 h
    nlinarith
  · intro h
    apply (div_eq_iff (ne_of_gt hL0)).2
    have hp := (eq_div_iff (ne_of_gt hLm)).1 h
    nlinarith

#print axioms wilson_contact
#print axioms cross_deficit
#print axioms weighted_deficit
#print axioms direct_gap
#print axioms repeated_gap
#print axioms direct_contact_difference
#print axioms direct_large_ratio
#print axioms inverse_difference
#print axioms lower_from_inverse_norm
#print axioms contact_update
#print axioms contact_cap
#print axioms contact_stationary
end DirectReferenceContact
