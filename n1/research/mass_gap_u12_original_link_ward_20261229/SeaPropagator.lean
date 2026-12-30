import XuGap.SeaPlane

/-!
# Resolvent identities for the original positive sea

The inverse is used only on admitted configurations at strictly
positive mass. The centered and raw entries differ by the unit term.
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] (U : Config n)

def green (m : ℝ) : Op n := (1 - overlap U) * (massive U m)⁻¹

theorem mass_commute (m : ℝ) :
    massive U m * (1 - overlap U) = (1 - overlap U) * massive U m := by
  simp only [massive,mul_sub,sub_mul,mul_one,one_mul,add_mul,mul_add,
    Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_sub]
  abel

variable {β m : ℝ} (ha : gaugeDensity β U ≠ 0)
include ha

theorem square_m (m : ℝ) : square U * massive U m = massive U m * square U := by
  simp only [massive,mul_add,add_mul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
    one_mul,mul_one,square_d U ha]

theorem cross_mass (m : ℝ) :
    star (massive U m) * (1-overlap U) + star (1-overlap U) * massive U m =
      ((2:ℂ) * m) • (1-square U) := by
  rw [chir_isometry (massive U m), chir_isometry (1-overlap U), soft_form,
    ← axialQ,soft_star U ha,axial_star U β ha,soft,
    add_mul,mul_add,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,(actual_axial U β ha).anti,
    axial_budget U ha]
  rw [two_mul,add_smul]
  abel

variable (hm : 0 < m)
include hm

theorem green_right : green U m * massive U m = 1-overlap U := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (massive_unit β U m ha hm)
  rw [green,mul_assoc,Matrix.nonsing_inv_mul _ h,mul_one]

theorem green_left : massive U m * green U m = 1-overlap U := by
  apply (massive_unit β U m ha hm).mul_right_cancel
  rw [mul_assoc,green_right U ha hm,mass_commute]

theorem green_square : square U * green U m = green U m * square U := by
  apply (massive_unit β U m ha hm).mul_right_cancel
  rw [mul_assoc,green_right U ha hm,mul_assoc,square_m U ha,← mul_assoc (green U m),
    green_right U ha hm,mul_sub,sub_mul,mul_one,one_mul,square_d U ha]

theorem inverse_contact :
    (massive U m)⁻¹ = 1 + (1-(m:ℂ)) • green U m := by
  have h := massive_unit β U m ha hm
  apply h.mul_right_cancel
  rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h),
    add_mul,one_mul,Algebra.smul_mul_assoc,green_right U ha hm,massive,
    Complex.ofReal_sub,Complex.ofReal_one]
  module

theorem green_real :
    green U m + star (green U m) = ((2:ℂ)*m) • (star (green U m) * green U m) := by
  apply (massive_unit β U m ha hm).mul_right_cancel
  apply (massive_unit β U m ha hm).star.mul_left_cancel
  rw [add_mul,mul_add,green_right U ha hm,← mul_assoc (star (massive U m)),
    ← star_mul,green_right U ha hm,cross_mass U ha,
    Algebra.smul_mul_assoc,Algebra.mul_smul_comm,mul_assoc (star (green U m)),
    green_right U ha hm,← mul_assoc (star (massive U m)),← star_mul,green_right U ha hm,
    square_complement U ha]

#print axioms XuGap.Measured.Sea.green
#print axioms XuGap.Measured.Sea.mass_commute
#print axioms XuGap.Measured.Sea.square_m
#print axioms XuGap.Measured.Sea.cross_mass
#print axioms XuGap.Measured.Sea.green_right
#print axioms XuGap.Measured.Sea.green_left
#print axioms XuGap.Measured.Sea.green_square
#print axioms XuGap.Measured.Sea.inverse_contact
#print axioms XuGap.Measured.Sea.green_real

end XuGap.Measured.Sea
