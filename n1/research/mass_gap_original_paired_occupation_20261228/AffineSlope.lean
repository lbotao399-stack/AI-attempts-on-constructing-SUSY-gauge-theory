import XuGap.NonnegativeEnd

/-!
# Nonnegative slope by testing the whole nonnegative half-line
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open scoped ComplexOrder

theorem nonnegative_slope {a b : ℂ} (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ a + t * b) :
    0 ≤ b := by
  have h0 := Complex.nonneg_iff.mp (h 0 le_rfl)
  have h1 := Complex.nonneg_iff.mp (h 1 zero_le_one)
  simp only [Complex.ofReal_zero,zero_mul,add_zero,Complex.ofReal_one,one_mul,
    Complex.add_im] at h0 h1
  refine Complex.nonneg_iff.mpr ⟨?_,by linarith [h0.2,h1.2]⟩
  apply le_of_not_gt
  intro hb
  let t := (a.re+1)/(-b.re)
  have ht : 0 ≤ t := div_nonneg (by linarith [h0.1]) (by linarith)
  have he : t * (-b.re) = a.re+1 := div_mul_cancel₀ _ (neg_ne_zero.mpr hb.ne)
  have hp := (Complex.nonneg_iff.mp (h t ht)).1
  rw [Complex.add_re,Complex.re_ofReal_mul] at hp
  linarith

end XuGap

#print axioms XuGap.nonnegative_slope
