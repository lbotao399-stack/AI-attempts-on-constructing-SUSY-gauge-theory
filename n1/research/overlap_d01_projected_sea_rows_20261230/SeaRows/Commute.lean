import SeaRows.Sea

/-! Commutation uses the massive inverse only. The massless matrix may be singular. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]
variable {β m : ℝ} {U : Config n} (h : Active β U m)

include h in
theorem through_raw (A : Op n) (ha : Commute A (massive U m)) :
    Commute A (raw U m) := by
  show A * raw U m = raw U m * A
  calc
    _ = raw U m * (massive U m * A) * raw U m := by
      rw [← mul_assoc,left_inverse h,one_mul]
    _ = _ := by rw [← ha.eq,mul_assoc, mul_assoc _ (massive U m),right_inverse h,mul_one]

theorem through_mass {A : Op n} (m : ℝ) (ha : Commute A (overlap U)) :
    Commute A (massive U m) := by
  show A * massive U m = massive U m * A
  simp only [massive,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,ha.eq]

include h in
theorem overlap_raw : Commute (overlap U) (raw U m) :=
  through_raw h _ (through_mass _ (Commute.refl _))

include h in
theorem energy_overlap : Commute (inverseEnergy U) (overlap U) := by
  show (star (overlap U) * overlap U) * overlap U = overlap U * (star (overlap U) * overlap U)
  rw [← mul_assoc (overlap U) (star (overlap U)),← actual_overlap_normal β U h.1]

include h in
theorem energy_raw : Commute (inverseEnergy U) (raw U m) :=
  through_raw h _ (through_mass _ (energy_overlap h))

theorem energy_adj {A : Op n} (ha : Commute (inverseEnergy U) A) :
    Commute (inverseEnergy U) (star A) := by
  simpa only [Commute,SemiconjBy,inverseEnergy,star_mul,star_star] using
    congrArg star ha.eq.symm

include h in
theorem energy_center : Commute (inverseEnergy U) (center U m) :=
  (energy_raw h).mul_right ((Commute.one_right _).sub_right (energy_overlap h))

theorem height_commutes {A : Op n} (ha : Commute (inverseEnergy U) A) (c : ℝ) :
    Commute (heightProjection U c) A := energyMask_commutes U _ A ha

#print axioms XuGap.SeaRows.through_raw
#print axioms XuGap.SeaRows.through_mass
#print axioms XuGap.SeaRows.overlap_raw
#print axioms XuGap.SeaRows.energy_overlap
#print axioms XuGap.SeaRows.energy_raw
#print axioms XuGap.SeaRows.energy_adj
#print axioms XuGap.SeaRows.energy_center
#print axioms XuGap.SeaRows.height_commutes

end XuGap.SeaRows
