import XuGap.PlusCompression
import XuGap.FourDifference
import XuGap.ReducedPfaffian

/-!
# The full plus mark and the unchanged minus columns

Its pencil always has the filled determinant when the complete
kernel is plus. Its unchanged rows determine the ordinary nullity.
-/

noncomputable section
open Matrix Module
open scoped Kronecker
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)}

def fullPlus (n : ℕ) (p : MajoranaPairs n) : ℝ := if p.1.2 = 0 then 1 else 0

theorem fullPlus_eq (n : ℕ) [NeZero n] : pairDiag (fullPlus n) = 1 - ordinaryMinus n := by
  ext ⟨⟨a,s⟩,y,d⟩ ⟨⟨b,t⟩,z,e⟩
  fin_cases a <;> fin_cases b <;>
    simp [pairDiag, pairLabel, fullPlus, ordinaryMinus, spinGrade, liftSpin, boxChir, sigmaZ,
      kronecker_apply, Matrix.one_apply, diagonal_apply, Prod.mk.injEq, Complex.real_smul,
      ite_and] <;>
    split_ifs <;> norm_num

theorem minus_grade_left (n : ℕ) [NeZero n] :
    spinGrade n * ordinaryMinus n = -ordinaryMinus n := by
  rw [ordinaryMinus, Algebra.mul_smul_comm,mul_sub,mul_one,spinGrade_square]
  module

theorem minus_grade_right (n : ℕ) [NeZero n] :
    ordinaryMinus n * spinGrade n = -ordinaryMinus n := by
  rw [ordinaryMinus, Algebra.smul_mul_assoc,sub_mul,one_mul,spinGrade_square]
  module

theorem minus_self (n : ℕ) [NeZero n] : star (ordinaryMinus n) = ordinaryMinus n := by
  rw [ordinaryMinus,star_smul,star_sub,star_one,spinGrade_star,star_trivial]

theorem fullPlus_weight (n : ℕ) [NeZero n] : plusWeight (fullPlus n) := by
  rw [plusWeight,fullPlus_eq,sub_mul,one_mul,minus_grade_right,ordinaryMinus]
  module

theorem plusKernel.full_pencil (k : plusKernel D K) (h : chargedOverlap D) :
    (pairPencil D (fullPlus n)).det = (D+K).det := by
  rw [k.pencil_det h (fullPlus_weight n),fullPlus_eq,sub_right_comm,sub_self,zero_sub,
    neg_mul,odd_kills_plus (minus_grade_right n) k.plus,neg_zero,add_zero,det_one,one_mul]

theorem plusKernel.nullity (k : plusKernel D K) (h : chargedOverlap D) :
    finrank ℂ (LinearMap.range (shiftedPlus D).mulVecLin) =
      finrank ℂ (LinearMap.range (ordinaryMinus n).mulVecLin) +
      finrank ℂ (LinearMap.ker D.mulVecLin) :=
  (fullPlus_weight n).rank_balance h.gw (by rw [k.full_pencil h]; exact k.regular h)

end XuGap

#print axioms XuGap.fullPlus_eq
#print axioms XuGap.minus_grade_left
#print axioms XuGap.minus_grade_right
#print axioms XuGap.minus_self
#print axioms XuGap.fullPlus_weight
#print axioms XuGap.plusKernel.full_pencil
#print axioms XuGap.plusKernel.nullity
