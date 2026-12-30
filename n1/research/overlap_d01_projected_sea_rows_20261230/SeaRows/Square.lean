import SeaRows.Sea

/-! Squared norms before spectral disintegration. The real part identity
is an equality of matrices, including every zero mode. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

include h in
theorem mass_square :
    star (massive U m) * massive U m =
      ((m^2:ℝ):ℂ) • (1 : Op n) + ((1 - m^2:ℝ):ℂ) • inverseEnergy U := by
  rw [mass_star,mass_split]
  have e : star (overlap U) * (1 - overlap U) +
      (1 - star (overlap U)) * overlap U = 0 := by
    rw [mul_sub,mul_one,sub_mul,one_mul]
    have q := circle h
    unfold inverseEnergy at q
    rw [show ∀ a b c : Op n, (b - c) + (a - c) = (a + b) - (c + c) from
      fun a b c => by abel,q,sub_self]
  have f : (1 - star (overlap U)) * (1 - overlap U) = 1 - inverseEnergy U := by
    rw [show ∀ D : Op n, (1 - star D) * (1 - D) =
        1 - (D + star D) + star D * D from fun D => by noncomm_ring,circle h,inverseEnergy]
    abel
  simp only [add_mul,mul_add,mul_smul_comm,smul_mul_assoc,smul_smul]
  rw [f]
  simp only [Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_one]
  generalize hA : star (overlap U) * (1 - overlap U) = A at e ⊢
  generalize hB : (1 - star (overlap U)) * overlap U = B at e ⊢
  rw [show B = -A from eq_neg_of_add_eq_zero_right e]
  unfold inverseEnergy
  module

include h in
theorem center_square :
    center U m * star (center U m) =
      raw U m * (1 - inverseEnergy U) * star (raw U m) := by
  rw [center,star_mul,← complement h]
  noncomm_ring

include h in
theorem cross_mass :
    (1 - overlap U) * star (massive U m) + massive U m * star (1 - overlap U) =
      (2 * (m:ℂ)) • (1 - inverseEnergy U) := by
  have e : (1 - overlap U) * star (overlap U) + overlap U * star (1 - overlap U) = 0 := by
    rw [star_sub,star_one,sub_mul,one_mul,mul_sub,mul_one,← actual_overlap_normal β U h.1]
    have q := circle h
    unfold inverseEnergy at q
    rw [show ∀ a b c : Op n, (b - c) + (a - c) = (a + b) - (c + c) from
      fun a b c => by abel,q,sub_self]
  rw [mass_split,star_add,star_smul,show star (m:ℂ) = m from by simp,
    mul_add,add_mul,smul_mul_assoc,mul_smul_comm,complement h]
  rw [show ∀ a b c : Op n, (a + c) + (b + c) = (a + b) + (c + c) from
    fun a b c => by abel,e]
  module

include h in
theorem positive_square :
    center U m + star (center U m) =
      (2 * (m:ℂ)) • (center U m * star (center U m)) := by
  have hs : star (massive U m) * star (raw U m) = 1 := by
    rw [← star_mul,left_inverse h,star_one]
  rw [center_square h,← smul_mul_assoc,← mul_smul_comm,← cross_mass h]
  rw [mul_add,add_mul,center,star_mul]
  rw [← mul_assoc (raw U m) (massive U m),left_inverse h,one_mul,
    ← mul_assoc (raw U m) (1 - overlap U),mul_assoc _ (star (massive U m)),hs,mul_one]

#print axioms XuGap.SeaRows.mass_square
#print axioms XuGap.SeaRows.center_square
#print axioms XuGap.SeaRows.cross_mass
#print axioms XuGap.SeaRows.positive_square

end XuGap.SeaRows
