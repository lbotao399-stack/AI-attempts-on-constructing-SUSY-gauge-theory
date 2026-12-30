import XuGap.WardDefectPad
import XuGap.WardGramCompare

/-!
# Right preconditioning does not change the missing dimension
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram
namespace XuGap.WardDefect

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A M D : Matrix J J ℂ) (X Y : Matrix I J ℂ)

def keep (I : Type*) [DecidableEq I] :=
  Matrix.fromBlocks D (0 : Matrix J I ℂ) (0 : Matrix I J ℂ) (1 : Matrix I I ℂ)

theorem keep_det : (keep D I).det = D.det := by
  rw [keep,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one]

theorem restore (hd : IsUnit D) :
    pad A X Y = pad (A * D⁻¹) (X * D⁻¹) Y * keep D I := by
  unfold pad keep
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
    add_zero,zero_add,Matrix.mul_assoc,
    Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).mp hd)]

theorem right_rank (hd : IsUnit D) :
    missing (pad (M * D⁻¹) (X * D⁻¹) Y) = missing (pad M X Y) := by
  rw [restore M D X Y hd]
  have h : IsUnit (keep D I).det := by
    rw [keep_det]
    exact (Matrix.isUnit_iff_isUnit_det D).mp hd
  exact missing_rank _ (Matrix.rank_mul_eq_left_of_isUnit_det _ _ h).symm

variable [Nonempty J]

theorem relative (hd : IsUnit D) (ha : Dominated A D)
    (B : Matrix J J ℂ) {r : ℝ} (hr : 0 ≤ r) (hb : small B)
    (h : A * D⁻¹ = M * D⁻¹ + (r:ℂ) • B) :
    ‖(pad A X Y).det‖ ≤ ‖D.det‖ * (∏ i, len (Y i) * len ((X * D⁻¹) i)) *
      r ^ missing (pad M X Y) := by
  have he := WardDefect.pad_bound _ _ B (X * D⁻¹) Y hr
    (ref_contract A D hd ha) hb h
  rw [right_rank M D X Y hd] at he
  rw [restore A D X Y hd,Matrix.det_mul,keep_det,norm_mul,Finset.prod_mul_distrib]
  exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans_eq (by ring)

#print axioms XuGap.WardDefect.keep
#print axioms XuGap.WardDefect.keep_det
#print axioms XuGap.WardDefect.restore
#print axioms XuGap.WardDefect.right_rank
#print axioms XuGap.WardDefect.relative

end XuGap.WardDefect
