import XuGap.WardGramPad
import XuGap.WardGramBorder

/-!
# Change the reference for an entire fermionic word

The comparison matrix need not be skew. It is allowed to depend
on the links. Its volume factor is paid once for the whole word.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.WardGram

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable (A D : Matrix J J ℂ) (F : Matrix I J ℂ)

def Dominated : Prop := ∀ T : Matrix J J ℂ, energy (A * T) ≤ energy (D * T)

theorem ref_pad (hd : IsUnit D) :
    (pad A F F).det = (pad (A * D⁻¹) (F * D⁻¹) F).det * D.det := by
  let R := Matrix.fromBlocks D 0 0 (1 : Matrix I I ℂ)
  have hr : R.det = D.det := by
    rw [show R = Matrix.fromBlocks D 0 0 (1 : Matrix I I ℂ) from rfl,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have he : pad A F F = pad (A * D⁻¹) (F * D⁻¹) F * R := by
    unfold pad R
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).mp hd)]
  rw [he,Matrix.det_mul,hr]

theorem ref_contract (hd : IsUnit D) (h : Dominated A D)
    (T : Matrix J J ℂ) : energy (A * D⁻¹ * T) ≤ energy T := by
  have he := h (D⁻¹ * T)
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hd),Matrix.one_mul] at he

theorem ref_det (hd : IsUnit D) (h : Dominated A D) :
    ‖(pad A F F).det‖ ≤ ‖D.det‖ * ∏ i, (len (F i) * len ((F * D⁻¹) i)) := by
  rw [ref_pad _ D _ hd, norm_mul, Finset.prod_mul_distrib, mul_comm,
    mul_comm (∏ i, len (F i))]
  exact mul_le_mul_of_nonneg_left
    (pad_bound _ _ _ (ref_contract A D hd h)) (norm_nonneg _)

#print axioms XuGap.WardGram.Dominated
#print axioms XuGap.WardGram.ref_pad
#print axioms XuGap.WardGram.ref_contract
#print axioms XuGap.WardGram.ref_det

end XuGap.WardGram
