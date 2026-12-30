import XuGap.WardGramCross

/-!
# Counting lengths and row normalization, including a zero row
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap.WardGram

variable {I J : Type*} [Fintype J]

def len (v : J → ℂ) : ℝ := ‖(EuclideanSpace.equiv J ℂ).symm v‖

theorem len_nonneg (v : J → ℂ) : 0 ≤ len v := norm_nonneg _

theorem len_sq (v : J → ℂ) : len v ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
  rw [len,PiLp.norm_sq_eq_of_L2]
  rfl

theorem len_zero (v : J → ℂ) : len v = 0 ↔ v = 0 := by
  rw [len,norm_eq_zero,EmbeddingLike.map_eq_zero_iff]

theorem len_smul (a : ℂ) (v : J → ℂ) :
    len (a • v) = ‖a‖ * len v := by
  simp only [len, map_smul, norm_smul]

def normalized (v : J → ℂ) := (len v : ℂ)⁻¹ • v

theorem restore (v : J → ℂ) : (len v : ℂ) • normalized v = v := by
  unfold normalized
  by_cases h : len v = 0
  · rw [(len_zero v).mp h,smul_zero,smul_zero]
  rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast h),one_smul]

theorem len_normalized (v : J → ℂ) : len (normalized v) ≤ 1 := by
  rw [normalized,len_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (len_nonneg v)]
  by_cases h : len v = 0
  · simp [h]
  rw [inv_mul_cancel₀ h]

variable [Fintype I]

def normalRows (F : Matrix I J ℂ) := Matrix.of fun i => normalized (F i)

theorem energy_rows (F : Matrix I J ℂ) :
    energy F = ∑ i, len (F i) ^ 2 := by
  simp only [energy_eq,len_sq]

theorem energy_normalRows (F : Matrix I J ℂ) :
    energy (normalRows F) ≤ Fintype.card I := by
  rw [energy_rows]
  calc
    _ ≤ ∑ _ : I, (1:ℝ) := by
      refine Finset.sum_le_sum ?_
      intro i _
      change len (normalized (F i)) ^ 2 ≤ 1
      nlinarith [len_normalized (F i), len_nonneg (normalized (F i))]
    _ = _ := by simp

#print axioms XuGap.WardGram.len
#print axioms XuGap.WardGram.len_nonneg
#print axioms XuGap.WardGram.len_sq
#print axioms XuGap.WardGram.len_zero
#print axioms XuGap.WardGram.len_smul
#print axioms XuGap.WardGram.normalized
#print axioms XuGap.WardGram.restore
#print axioms XuGap.WardGram.len_normalized
#print axioms XuGap.WardGram.normalRows
#print axioms XuGap.WardGram.energy_rows
#print axioms XuGap.WardGram.energy_normalRows

end XuGap.WardGram
