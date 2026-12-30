import XuGap.WardGramFilter

/-!
# Gather all inverse powers of the clipping threshold
-/

noncomputable section
open scoped BigOperators
open XuGap.WardGram
namespace XuGap.WardDefect

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    {k : ℕ} (g : Fin k → ℝ) {c t m z : ℝ} (d : ℕ)

theorem square_price (hc : 0 ≤ c) (ht : 0 < t) (hm : 0 ≤ m) :
    (peak A t * (∏ i, Real.sqrt (c*t⁻¹) * g i) * Real.sqrt ((m/t)^d)) ^ 2 =
      (m^d * c^k * (∏ i, g i)^2 * ∏ j, max t (singular A j)) / t^(k+d) := by
  rw [mul_pow,Real.sq_sqrt (pow_nonneg (div_nonneg hm ht.le) _),mul_pow,peak,
    Real.sq_sqrt (Finset.prod_nonneg fun i _ => (clip_pos A ht i).le),
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    mul_pow,pow_right_comm,Real.sq_sqrt (mul_nonneg hc (inv_nonneg.mpr ht.le))]
  simp only [clipped,mul_pow,inv_pow,div_pow,pow_add,div_eq_mul_inv,mul_inv]
  ring

theorem strip (hc : 0 ≤ c) (ht : 0 < t) (hm : 0 ≤ m) (hz : 0 ≤ z)
    (h : z ≤ peak A t * (∏ i, Real.sqrt (c*t⁻¹) * g i) * Real.sqrt ((m/t)^d)) :
    t^(k+d) * z^2 ≤ m^d * c^k * (∏ i, g i)^2 * ∏ j, max t (singular A j) := by
  have hh := pow_le_pow_left₀ hz h 2
  rw [square_price A g d hc ht hm,le_div_iff₀ (pow_pos ht _),mul_comm] at hh
  exact hh

#print axioms XuGap.WardDefect.square_price
#print axioms XuGap.WardDefect.strip

end XuGap.WardDefect
