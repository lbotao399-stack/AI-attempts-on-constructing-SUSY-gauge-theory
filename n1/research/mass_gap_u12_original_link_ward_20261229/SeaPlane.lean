import XuGap.AxialPlane
import XuGap.VacuumSign

/-!
# The positive sea on an admitted gauge configuration

All matrices below are the actual half-overlap matrices. The squared
height is H², with H the Hermitian overlap. Q is its axial partner.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] (U : Config n)

def square : Op n := hermD U * hermD U

def soft (m : ℝ) : Op n := hermD U + (m:ℂ) • axialQ U

theorem soft_form (m : ℝ) : chir * massive U m = soft U m := by
  rw [massive,mul_add,Algebra.mul_smul_comm,Algebra.mul_smul_comm,mul_one,
    Complex.ofReal_sub,Complex.ofReal_one,soft,hermD,axialQ,mul_sub,mul_one]
  module

theorem chir_split : chir = hermD U + axialQ U := by
  rw [hermD,axialQ,mul_sub,mul_one]
  abel

omit [NeZero n] in
theorem chir_isometry (A B : Op n) :
    star A * B = star (chir*A) * (chir*B) := by
  rw [star_mul,chir_star,← mul_assoc, mul_assoc (star A),chir_sq,mul_one]

variable {β : ℝ} (ha : gaugeDensity β U ≠ 0)
include ha

theorem axial_budget : axialQ U * axialQ U = 1-square U := by
  exact eq_sub_of_add_eq' (actual_axial U β ha).circle

theorem square_star : star (square U) = square U := by
  rw [square,star_mul,(actual_axial U β ha).herm]

theorem square_q : square U * axialQ U = axialQ U * square U := by
  have e := (actual_axial U β ha).anti
  rw [square,mul_assoc,e,mul_neg,← mul_assoc,e,neg_mul,neg_neg,mul_assoc]

theorem square_chir : square U * chir = chir * square U := by
  rw [chir_split U,mul_add,add_mul,square_q U ha,square,mul_assoc]

theorem square_d : square U * overlap U = overlap U * square U := by
  have e : overlap U = chir * hermD U := by rw [hermD,← mul_assoc,chir_sq,one_mul]
  rw [e,← mul_assoc,square_chir U ha,mul_assoc,mul_assoc, square, mul_assoc]

theorem square_actual : star (overlap U) * overlap U = square U := by
  rw [chir_isometry,← hermD,(actual_axial U β ha).herm]
  rfl

theorem square_complement :
    star (1-overlap U) * (1-overlap U) = 1-square U := by
  rw [chir_isometry,← axialQ,axial_star U β ha,axial_budget U ha]

theorem soft_star (m : ℝ) : star (soft U m) = soft U m := by
  rw [soft,star_add,star_smul,(actual_axial U β ha).herm,axial_star U β ha]
  simp

theorem soft_sq (m : ℝ) :
    soft U m * soft U m = square U + ((m:ℂ)*(m:ℂ)) • (1-square U) := by
  rw [soft,add_mul,mul_add,mul_add,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
    Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,
    (actual_axial U β ha).anti,axial_budget U ha,smul_neg,← square]
  abel

theorem massive_square (m : ℝ) :
    star (massive U m) * massive U m = square U + ((m:ℂ)*(m:ℂ)) • (1-square U) := by
  rw [chir_isometry,soft_form,soft_star U ha,soft_sq U ha]

#print axioms XuGap.Measured.Sea.square
#print axioms XuGap.Measured.Sea.soft
#print axioms XuGap.Measured.Sea.soft_form
#print axioms XuGap.Measured.Sea.chir_split
#print axioms XuGap.Measured.Sea.chir_isometry
#print axioms XuGap.Measured.Sea.axial_budget
#print axioms XuGap.Measured.Sea.square_star
#print axioms XuGap.Measured.Sea.square_q
#print axioms XuGap.Measured.Sea.square_chir
#print axioms XuGap.Measured.Sea.square_d
#print axioms XuGap.Measured.Sea.square_actual
#print axioms XuGap.Measured.Sea.square_complement
#print axioms XuGap.Measured.Sea.soft_star
#print axioms XuGap.Measured.Sea.soft_sq
#print axioms XuGap.Measured.Sea.massive_square

end XuGap.Measured.Sea
