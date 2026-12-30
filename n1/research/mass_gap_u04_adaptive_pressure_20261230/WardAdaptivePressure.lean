import XuGap.WardAdaptiveQuotient

/-!
# Two ordinary masses on a whole spectral band
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram
namespace XuGap.WardAdaptive

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

theorem slice_sum (t : ℝ) :
    ∑ i, slice (levels A i) (t^2) = count A 2 t := by
  simp only [slice,square,count,fraction,band,pow_mul]

theorem square_prod (t : ℝ) :
    ∏ i, square (levels A i) (t^2) = pressure A 2 t ^ 8 := by
  have h := pressure_pow A (show 0 < 2 by decide) t
  rw [show (8:ℕ)=4*2 by decide,h]
  simp only [square,band,pow_mul]

theorem raised_quotient {t : ℝ} (ht : 0 < t) (hs : 2*t^2 < 1) (h : ∀ i, levels A i ≤ 1) :
    ratio A (t^2)^8 ≤ Real.exp (count A 2 t) * pressure A 2 t ^ 8 ∧
    pressure A 2 t ^ 8 ≤ Real.exp (2 * count A 2 t) * ratio A (t^2)^8 := by
  have hx (i : I) := slot_estimate (levels_nonneg A i) (h i) (pow_pos ht 2) hs.le
  rw [ratio_eight A (pow_pos ht 2) hs,← square_prod,← slice_sum]
  constructor
  · rw [Real.exp_sum,← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i _ => sq_nonneg _) (fun i _ => (hx i).1)
  · rw [Finset.mul_sum,Real.exp_sum,← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i _ => (square_pos _ (pow_pos ht 2)).le)
      (fun i _ => (hx i).2)

theorem capped {t : ℝ} (ht : 0 < t) (hs : 2*t^2 < 1) (h : ∀ i, levels A i ≤ 1)
    (hc : count A 2 t ≤ 16) :
    ratio A (t^2) ≤ Real.exp 2 * pressure A 2 t ∧
    pressure A 2 t ≤ Real.exp 4 * ratio A (t^2) := by
  have hb := raised_quotient A ht hs h
  constructor
  · apply le_of_pow_le_pow_left₀ (show 8 ≠ 0 by decide)
      (mul_nonneg (Real.exp_pos _).le (pressure_nonneg _ _ _))
    rw [mul_pow,← Real.exp_nat_mul]
    refine hb.1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [Real.exp_le_exp]
    push_cast
    linarith
  · apply le_of_pow_le_pow_left₀ (show 8 ≠ 0 by decide)
      (mul_nonneg (Real.exp_pos _).le (ratio_pos A (pow_pos ht 2) hs).le)
    rw [mul_pow,← Real.exp_nat_mul]
    refine hb.2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [Real.exp_le_exp]
    push_cast
    linarith

#print axioms XuGap.WardAdaptive.slice_sum
#print axioms XuGap.WardAdaptive.square_prod
#print axioms XuGap.WardAdaptive.raised_quotient
#print axioms XuGap.WardAdaptive.capped

end XuGap.WardAdaptive
