import XuGap.CrossedKernel

/-!
# The exact two-sided chiral reflection of the half overlap
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.WardDefect

variable {n : ℕ} [NeZero n] (U : Config n) (m : ℝ)

def opposite := -polarity (wilsonH U)

theorem both_grades : chir + opposite U = (2:ℂ) • axialQ U := by
  rw [opposite,axialQ_formula]
  module

omit [NeZero n] in
theorem left_unit : (chir (n := n))ᴴ * chir = 1 := by
  change star (chir (n := n)) * chir = 1
  rw [chir_star,chir_sq]

variable {β : ℝ} (hu : gaugeDensity β U ≠ 0)
include hu

theorem right_unit : (opposite U)ᴴ * opposite U = 1 := by
  change star (opposite U) * opposite U = 1
  rw [opposite,star_neg,neg_mul_neg,polarity_star β U hu,polarity_sq β U hu]

theorem reflection :
    chir * overlap U = -(overlap U * opposite U) := by
  rw [overlap,opposite,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_one,
    ← Matrix.mul_assoc,chir_sq,Matrix.one_mul,Matrix.mul_neg,Matrix.add_mul,
    Matrix.one_mul,Matrix.mul_assoc,polarity_sq β U hu,Matrix.mul_one,
    smul_neg,neg_neg,add_comm]

theorem majorana_pair :
    chir * (charge * overlap U) = -((charge * overlap U) * opposite U) := by
  rw [← Matrix.mul_assoc,charge_grading,Matrix.mul_assoc,reflection U hu,
    Matrix.mul_neg,Matrix.mul_assoc]

theorem contact_pair :
    (massive U m - 1) * opposite U = chir * (massive U m - 1) := by
  have h : massive U m - 1 = ((1-m:ℝ):ℂ) • (overlap U - 1) := by
    rw [massive]
    push_cast
    module
  rw [h,Matrix.smul_mul,Matrix.mul_smul]
  have hb : (overlap U - 1) * opposite U = chir * (overlap U - 1) := by
    rw [overlap,opposite,Matrix.mul_neg,Matrix.sub_mul,Matrix.one_mul,
      Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,polarity_sq β U hu,
      Matrix.mul_one,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_add,
      Matrix.mul_one,← Matrix.mul_assoc,chir_sq,Matrix.one_mul]
    module
  rw [hb]

#print axioms XuGap.WardDefect.opposite
#print axioms XuGap.WardDefect.both_grades
#print axioms XuGap.WardDefect.left_unit
#print axioms XuGap.WardDefect.right_unit
#print axioms XuGap.WardDefect.reflection
#print axioms XuGap.WardDefect.majorana_pair
#print axioms XuGap.WardDefect.contact_pair

end XuGap.WardDefect
