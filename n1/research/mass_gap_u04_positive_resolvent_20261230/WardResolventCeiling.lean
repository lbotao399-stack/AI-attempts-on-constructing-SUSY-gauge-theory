import XuGap.WardGramNormal
import XuGap.WardGramFilter

/-!
# The actual squared levels lie in the closed unit interval
-/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.WardGram
namespace XuGap.WardResolvent

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem diag_square (B : Matrix I I ℂ) (i : I) :
    0 ≤ ((Bᴴ * B) i i).re := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  exact sq_nonneg _

theorem level_cap (A B : Matrix I I ℂ) (z : ℝ) (hz : 0 ≤ z)
    (h : Aᴴ * A = 1 - (z:ℂ) • (Bᴴ * B)) (i : I) :
    levels A i ≤ 1 := by
  have h₁ : Matrix.diagonal (fun k => (levels A k:ℂ)) =
      1 - (z:ℂ) • ((B * frame A)ᴴ * (B * frame A)) := by
    calc
      _ = (frame A)ᴴ * ((Aᴴ * A) * frame A) := by
        rw [apply_frame, ← Matrix.mul_assoc,frame_unit,Matrix.one_mul]
      _ = _ := by
        rw [h, sub_mul,one_mul, mul_sub,frame_unit,smul_mul_assoc,
          mul_smul_comm,Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
  have h₂ := congrArg (fun M : Matrix I I ℂ => (M i i).re) h₁
  simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply,Matrix.one_apply_eq,
    Matrix.smul_apply,smul_eq_mul,Complex.sub_re,Complex.one_re,Complex.ofReal_re,
    Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] at h₂
  exact h₂.trans_le (sub_le_self _ (mul_nonneg hz (diag_square _ i)))

variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (m : ℝ)

theorem physical_cap (hu : gaugeDensity β U ≠ 0) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (i : Fin (slotCount n)) : levels (kernel U m) i ≤ 1 :=
  level_cap _ _ _ (by nlinarith) (normal_formula β U hu m) i

#print axioms XuGap.WardResolvent.diag_square
#print axioms XuGap.WardResolvent.level_cap
#print axioms XuGap.WardResolvent.physical_cap

end XuGap.WardResolvent
