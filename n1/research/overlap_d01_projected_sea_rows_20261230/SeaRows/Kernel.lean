import SeaRows.Heights

/-! At height zero the inverse costs exactly the reciprocal mass on the original kernel. At height one the centered coefficient vanishes. -/
noncomputable section
open scoped ComplexOrder Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

theorem overlap_kernel (U : Config n) : overlap U * heightProjection U 0 = 0 := by
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [← Matrix.star_eq_conjTranspose,star_mul,height_self,mul_assoc,← mul_assoc (star (overlap U))]
  change heightProjection U 0 * (inverseEnergy U * heightProjection U 0) = 0
  rw [height_energy]
  simp

include h in
theorem raw_kernel :
    raw U m * heightProjection U 0 = (m:ℂ)⁻¹ • heightProjection U 0 := by
  have h₀ : massive U m * heightProjection U 0 = (m:ℂ) • heightProjection U 0 := by
    rw [massive,add_mul,smul_mul_assoc,one_mul,smul_mul_assoc,overlap_kernel,smul_zero,add_zero]
  have h₁ : (m:ℂ) • (raw U m * heightProjection U 0) = heightProjection U 0 := by
    rw [← mul_smul_comm,← h₀,← mul_assoc,left_inverse h,one_mul]
  exact (inv_smul_eq_iff₀ (by exact_mod_cast h.2.1.ne' : (m:ℂ) ≠ 0)).mpr h₁.symm |>.symm

include h in
theorem center_kernel :
    center U m * heightProjection U 0 = (m:ℂ)⁻¹ • heightProjection U 0 := by
  rw [center,mul_assoc,sub_mul,one_mul,overlap_kernel,sub_zero,raw_kernel h]

include h in
theorem top_complement : (1 - overlap U) * heightProjection U 1 = 0 := by
  have t : star (1 - overlap U) * (1 - overlap U) = 1 - inverseEnergy U := by
    rw [star_sub,star_one,sub_mul,one_mul,mul_sub,mul_one]
    have e := circle h
    unfold inverseEnergy at e ⊢
    rw [show ∀ a b c : Op n, 1 - a - (b - c) = 1 - (a+b) + c from fun a b c => by abel,e]
    abel
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [← Matrix.star_eq_conjTranspose,star_mul,height_self,mul_assoc,
    ← mul_assoc (star (1 - overlap U)),t,sub_mul,one_mul,height_energy]
  simp

include h in
theorem center_top : center U m * heightProjection U 1 = 0 := by
  rw [center,mul_assoc,top_complement h,mul_zero]

#print axioms XuGap.SeaRows.overlap_kernel
#print axioms XuGap.SeaRows.raw_kernel
#print axioms XuGap.SeaRows.center_kernel
#print axioms XuGap.SeaRows.top_complement
#print axioms XuGap.SeaRows.center_top

end XuGap.SeaRows
