import XuGap.FullPlusMark
import XuGap.GradeNormal

/-!
# The reduced square is the determinant of a minus Gram matrix

Extend the compression by the identity on plus. All operations
are on the original full slots, including the determinant.
-/

noncomputable section
open Matrix
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)}

local notation "M" => ordinaryMinus n

def minusGram (D : CBlock (FullSlot n)) :=
  1 - M + star (D * M) * (D * M)

theorem chargedOverlap.minus_energy (h : chargedOverlap D) :
    star (D * M) * (D * M) = M * D * M := by
  have he : M * star D * M = M * D * M := by
    rw [← h.conjugate, ← mul_assoc,← mul_assoc, mul_assoc _ (spinGrade n) M,
      minus_grade_right, minus_grade_left,neg_mul,neg_mul_neg]
  apply smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0)
  dsimp only
  rw [Matrix.star_mul, minus_self,mul_assoc, ← mul_assoc (star D) D, ← Algebra.mul_smul_comm,
    ← Algebra.smul_mul_assoc, ← h.circle,← mul_assoc,mul_add,add_mul,he,two_smul]

theorem chargedOverlap.minus_det (h : chargedOverlap D) :
    (minusGram D).det = (pairPencil D (fullPlus n)).det := by
  have he : pairPencil D (fullPlus n) = 1 + M * (D-1) := by
    rw [pairPencil,fullPlus_eq,sub_mul,one_mul,mul_sub,mul_one,mul_sub,mul_one]
    abel
  have hx : minusGram D = 1 + M * (D-1) * M := by
    rw [minusGram,h.minus_energy,mul_sub,mul_one,sub_mul,ordinaryMinus_square]
    abel
  rw [he,hx,det_one_add_mul_comm,← mul_assoc,ordinaryMinus_square]

theorem plusKernel.minus_det (k : plusKernel D K) (h : chargedOverlap D) (hn : Even n) :
    (minusGram D).det = (reducedPf D K : ℂ)^2 := by
  rw [h.minus_det,k.full_pencil h,k.reduced_square h hn]

theorem minusGram_identity (n : ℕ) [NeZero n] : minusGram (1 : CBlock (FullSlot n)) = 1 := by
  rw [minusGram,one_mul,minus_self,ordinaryMinus_square,sub_add_cancel]

end XuGap

#print axioms XuGap.chargedOverlap.minus_energy
#print axioms XuGap.chargedOverlap.minus_det
#print axioms XuGap.plusKernel.minus_det
#print axioms XuGap.minusGram_identity
