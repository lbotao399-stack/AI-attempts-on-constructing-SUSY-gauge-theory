import SeaRows.Commute
import XuGap.ActualD01SpectralCharge

/-! The native chiral involution and charge bilinear form at positive mass. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

open ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew

include h in
theorem mass_chir : star (massive U m) = chir * massive U m * chir := by
  rw [mass_star,mass_split,actual_overlap_star β U h.1,mul_add,add_mul,
    mul_smul_comm,smul_mul_assoc,mul_sub,mul_one,sub_mul,actual_chir_sq]

include h in
theorem raw_chir : star (raw U m) = chir * raw U m * chir :=
  inverse_chir_conjugate _ _ _ (left_inverse h) (right_inverse h) actual_chir_sq (mass_chir h)

include h in
theorem center_order : (1 - overlap U) * raw U m = center U m :=
  ((Commute.one_left _).sub_left (overlap_raw h)).eq

include h in
theorem center_chir : star (center U m) = chir * center U m * chir := by
  rw [center,star_mul,raw_chir h,star_sub,star_one,actual_overlap_star β U h.1]
  calc
    _ = chir * raw U m * chir - chir * overlap U * (chir * chir) * raw U m * chir := by
      noncomm_ring
    _ = _ := by rw [actual_chir_sq,mul_one,mul_assoc chir (overlap U),(overlap_raw h).eq]
                noncomm_ring

include h in
theorem raw_charge : (raw U m)ᵀ * charge = charge * raw U m := by
  have e : (raw U m)ᵀ * (massive U m)ᵀ = 1 := by
    rw [← Matrix.transpose_mul,right_inverse h,Matrix.transpose_one]
  calc
    _ = (raw U m)ᵀ * (charge * massive U m) * raw U m := by
      rw [mul_assoc,mul_assoc,right_inverse h,mul_one]
    _ = _ := by rw [← actual_massive_charge_bilinear β U h.1,← mul_assoc,e,one_mul]

include h in
theorem center_charge : (center U m)ᵀ * charge = charge * center U m := by
  rw [center,Matrix.transpose_mul,mul_assoc,raw_charge h,← mul_assoc,Matrix.transpose_sub,
    Matrix.transpose_one,sub_mul,one_mul,actual_overlap_charge_bilinear β U h.1,
    show charge - charge * overlap U = charge * (1 - overlap U) from by rw [mul_sub,mul_one],
    mul_assoc,center_order h]
  rfl

include h in
theorem height_charge (c : ℝ) {A : Op n} (ha : Commute (inverseEnergy U) A)
    (hC : Aᵀ * charge = charge * A) :
    (heightProjection U c * A)ᵀ * charge = charge * (heightProjection U c * A) := by
  have he : (heightProjection U c)ᵀ * charge = charge * heightProjection U c :=
    energy_mask_charge_transpose β U h.1 _
  rw [Matrix.transpose_mul,mul_assoc,he,← mul_assoc,hC,mul_assoc,(height_commutes ha c).eq]

#print axioms XuGap.SeaRows.mass_chir
#print axioms XuGap.SeaRows.raw_chir
#print axioms XuGap.SeaRows.center_order
#print axioms XuGap.SeaRows.center_chir
#print axioms XuGap.SeaRows.raw_charge
#print axioms XuGap.SeaRows.center_charge
#print axioms XuGap.SeaRows.height_charge

end XuGap.SeaRows
