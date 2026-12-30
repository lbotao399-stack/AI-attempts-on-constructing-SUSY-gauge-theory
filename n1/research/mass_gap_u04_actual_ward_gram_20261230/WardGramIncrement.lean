import XuGap.WardGramRank
import XuGap.WardGramLoss

/-!
# A one-sided change of cutoff using only the first moment

The lower endpoint s = 0 is included, even at exact zero modes.
No inverse, ratio or logarithm at s is needed.
-/

noncomputable section
open scoped Matrix BigOperators
namespace XuGap.WardGram

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    {p : ℕ} {s t : ℝ}

theorem pressure_pos (p : ℕ) (ht : 0 < t) : 0 < pressure A p t :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr (smooth_det A p t ht)) _

theorem fraction_change (p : ℕ) (ht : 0 < t) (i : I) :
    1 - band A p s i / band A p t i =
      (1 - (s/t)^(2*p)) * fraction A p t i := by
  have hp := band_pos A p t ht i
  rw [fraction,div_pow]
  rw [← mul_div_assoc, sub_eq_iff_eq_add,← add_div,eq_div_iff hp.ne',one_mul,
    sub_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')]
  unfold band
  ring

#print axioms XuGap.WardGram.pressure_pos
#print axioms XuGap.WardGram.fraction_change

end XuGap.WardGram
