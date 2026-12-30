import XuGap.WardGramCompare
import XuGap.WardGramSolve

/-!
# Two different borders and a common determinant reference
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open XuGap.WardGram
namespace XuGap.WardContact

variable {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ}
    (A D : Matrix (Fin N) (Fin N) ℂ) (X Y : Matrix I (Fin N) ℂ)

theorem unequal (hd : IsUnit D) (h : Dominated A D) :
    ‖(pad A X Y).det‖ ≤ ‖D.det‖ * ∏ i, (len (Y i) * len ((X * D⁻¹) i)) := by
  let R := Matrix.fromBlocks D 0 0 (1 : Matrix I I ℂ)
  have hr : R.det = D.det := by
    rw [show R = Matrix.fromBlocks D 0 0 (1 : Matrix I I ℂ) from rfl,
      Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one]
  have he : pad A X Y = pad (A * D⁻¹) (X * D⁻¹) Y * R := by
    unfold pad R
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
      add_zero,zero_add,Matrix.mul_assoc,
      Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).mp hd)]
  rw [he,Matrix.det_mul,hr,norm_mul,Finset.prod_mul_distrib,mul_comm,
    mul_comm (∏ i, len (Y i))]
  exact mul_le_mul_of_nonneg_left (pad_bound _ _ _ (ref_contract A D hd h)) (norm_nonneg _)

theorem modified (hd : IsUnit D) (h : Dominated A D) (Q : Matrix (Fin N) (Fin N) ℂ)
    {C : ℝ} (hc : ‖Q * D⁻¹‖ ≤ C)
    {z : ℂ} (hz : z^2 = (pad A (X * Q) X).det) :
    ‖z‖ ≤ Real.sqrt ‖D.det‖ * ∏ i, (Real.sqrt C * len (X i)) := by
  have ht := unequal A D (X * Q) X hd h
  rw [← hz,norm_pow,Matrix.mul_assoc X] at ht
  have hh : 0 ≤ C := (norm_nonneg _).trans hc
  have hn := Finset.prod_nonneg (s := Finset.univ)
    (fun i _ => mul_nonneg (Real.sqrt_nonneg C) (len_nonneg (X i)))
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hn)
  rw [mul_pow,Real.sq_sqrt (norm_nonneg _),← Finset.prod_pow]
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine Finset.prod_le_prod (fun i _ => mul_nonneg (len_nonneg _) (len_nonneg _)) ?_
  intro i _
  rw [mul_pow,Real.sq_sqrt hh,Matrix.mul_apply_eq_vecMul]
  have hb := (len_mul (Q * D⁻¹) (X i)).trans
    (mul_le_mul_of_nonneg_right hc (len_nonneg _))
  exact (mul_le_mul_of_nonneg_left hb (len_nonneg _)).trans_eq (by ring)

#print axioms XuGap.WardContact.unequal
#print axioms XuGap.WardContact.modified

end XuGap.WardContact
