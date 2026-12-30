import XuGap.WardImbalancePencil
import XuGap.WardImbalanceHalf
import XuGap.WardImbalanceSkew

/-!
# Individual factors for the chiral pair
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
open XuGap.ActualU1SourceWellDefinedU01
namespace XuGap.WardImbalance

variable {n : ℕ} [NeZero n]

variable (a b : ℂ)

omit [NeZero n] in
theorem grade_comm : half n * source n a b = source n a b * half n := by
  rw [source,weighted,mul_add,add_mul,Algebra.mul_smul_comm,Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc,Algebra.smul_mul_assoc,mul_one,one_mul,half_grade]

omit [NeZero n] in
theorem grade_charge : (source n a b)ᵀ * charge = charge * source n a b := by
  rw [source,weighted,Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,
    Matrix.transpose_one,grading_transpose,add_mul,mul_add,Algebra.smul_mul_assoc,
    Algebra.smul_mul_assoc,Algebra.mul_smul_comm,Algebra.mul_smul_comm,one_mul,mul_one,
    charge_grading]

def current (U : Config n) (a b t : ℂ) :=
  perturbed charge (overlap U) (leftFactor (half n) (source n a b))
    (rightFactor (half n) (source n a b)) t

theorem current_skew {U : Config n} {β : ℝ} (hu : gaugeDensity β U ≠ 0) (t : ℂ) :
    (current U a b t)ᵀ = -(current U a b t) := by
  have hp : (half n)ᵀ * charge = charge * (1-half n) := by rw [half_transpose,half_charge]
  exact perturb_transpose _ _ _ _ charge_transpose (move_charge hu)
    (exchange _ _ _ hp (grade_charge a b) (grade_comm a b))
    (exchange_back _ _ _ hp (grade_charge a b) (grade_comm a b)) t

theorem current_det (U : Config n) (t : ℂ) :
    (current U a b t).det =
      (charge (n := n)).det * (1 - t • ((1-source n a b) * (1-overlap U))).det := by
  rw [current,perturb_det,close_product _ _ half_square (grade_comm a b)]

theorem letter_det (U : Config n) :
    (current U a b 1).det = (charge (n := n) * pencil U a b).det := by
  rw [current_det,Matrix.det_mul,one_smul,sub_mul,one_mul,pencil]
  congr 2
  abel

#print axioms XuGap.WardImbalance.grade_comm
#print axioms XuGap.WardImbalance.grade_charge
#print axioms XuGap.WardImbalance.current
#print axioms XuGap.WardImbalance.current_skew
#print axioms XuGap.WardImbalance.current_det
#print axioms XuGap.WardImbalance.letter_det

end XuGap.WardImbalance
