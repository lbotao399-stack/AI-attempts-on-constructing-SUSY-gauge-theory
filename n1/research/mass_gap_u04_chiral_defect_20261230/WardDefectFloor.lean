import XuGap.WardGramNormal
import XuGap.WardGramFilter

/-!
# The bare mass is a floor on every ordered level for 0 ≤ m ≤ 1
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.WardDefect

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem slot_square (B : Matrix I I ℂ) (i : I) :
    0 ≤ ((Bᴴ * B) i i).re := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,
    Complex.star_def, mul_comm, Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem floor_level (A B : Matrix I I ℂ) {x y : ℝ} (hy : 0 ≤ y)
    (h : Aᴴ*A = (x:ℂ) • (1 : Matrix I I ℂ) + (y:ℂ) • (Bᴴ*B)) (i : I) :
    x ≤ levels A i := by
  have hd : (frame A)ᴴ * (Aᴴ * A) * frame A = Matrix.diagonal (fun j => (levels A j:ℂ)) := by
    rw [Matrix.mul_assoc,apply_frame,← Matrix.mul_assoc,frame_unit,Matrix.one_mul]
  rw [h,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_one,frame_unit] at hd
  have hB : (frame A)ᴴ * (Bᴴ * B) * frame A = (B * frame A)ᴴ * (B * frame A) := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hB] at hd
  have e := congrArg (fun T : Matrix I I ℂ => (T i i).re) hd
  simp only [Matrix.add_apply,Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Matrix.diagonal_apply_eq, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] at e
  exact le_of_le_of_eq (le_add_of_nonneg_right (mul_nonneg hy (slot_square _ _))) e

variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (m : ℝ)

theorem mass_gram (hu : gaugeDensity β U ≠ 0) :
    (kernel U m)ᴴ * kernel U m = ((m^2:ℝ):ℂ) • (1 : Matrix (Fin (slotCount n)) (Fin (slotCount n)) ℂ) +
      ((1-m^2:ℝ):ℂ) • ((kernel U 0)ᴴ * kernel U 0) := by
  rw [normal_formula β U hu m,normal_formula β U hu 0]
  push_cast
  module

theorem mass_floor (hu : gaugeDensity β U ≠ 0) (hm : 0 ≤ m) (hm₁ : m ≤ 1)
    (i : Fin (slotCount n)) : m ≤ singular (kernel U m) i := by
  have h := floor_level _ _ (show 0 ≤ 1-m^2 by nlinarith) (mass_gram β U m hu) i
  rw [← singular_sq] at h
  have he : 0 ≤ singular (kernel U m) i := Real.sqrt_nonneg _
  nlinarith

#print axioms XuGap.WardDefect.slot_square
#print axioms XuGap.WardDefect.floor_level
#print axioms XuGap.WardDefect.mass_gram
#print axioms XuGap.WardDefect.mass_floor

end XuGap.WardDefect
