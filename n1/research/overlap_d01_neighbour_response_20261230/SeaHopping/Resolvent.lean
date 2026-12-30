import SeaHopping.Modulus

/-! Commutation and the exact mass expansion on the original positive-sea support. In particular no cancellation by the massless vacuum enters. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ} (h : Active β U m)

theorem rotor_linear (U : Config n) : rotorH U = (2:ℂ) • overlap U - 1 := by
  rw [overlap,rotorH]
  module

theorem jump_linear (adm : gaugeDensity β U ≠ 0) :
    jump U = (2:ℂ) • (overlap U - star (overlap U)) := by
  rw [jump_eq adm,rotor_linear,star_sub,star_one,star_smul,show star (2:ℂ)=2 by norm_num]
  module

include h in
theorem central (L : Op n) (ha : Commute L (overlap U)) : Commute L (center U m) :=
  (through_raw h _ (through_mass _ ha)).mul_right ((Commute.one_right _).sub_right ha)

theorem overlap_normal (adm : gaugeDensity β U ≠ 0) :
    Commute (star (overlap U)) (overlap U) := actual_overlap_normal β U adm

include h in
theorem jump_commutes : Commute (jump U) (raw U m) := by
  rw [jump_linear h.1]
  exact through_raw h _ (through_mass _
    (((Commute.refl _).sub_left (overlap_normal h.1)).smul_left _))

include h in
theorem rotor_center : Commute (rotorH U) (center U m) := by
  rw [rotor_linear]
  exact central h _ (((Commute.refl _).smul_left _).sub_left (Commute.one_left _))

include h in
theorem rotor_center_star : Commute (rotorH U) (star (center U m)) := by
  have e := (central h _ (overlap_normal h.1)).star_star
  rw [star_star] at e
  rw [rotor_linear]
  exact (e.smul_left _).sub_left (Commute.one_left _)

include h in
theorem rotor_jump : Commute (rotorH U) (jump U) := by
  rw [rotor_linear,jump_linear h.1]
  exact ((((Commute.refl _).sub_right (overlap_normal h.1).symm).smul_left _).sub_left
    (Commute.one_left _)).smul_right _

include h in
theorem raw_growth :
    raw U m * star (raw U m) =
      1 + ((1 - m^2:ℝ):ℂ) • (center U m * star (center U m)) := by
  have e := positive_square h
  rw [contact h,star_add,star_one,star_smul,show star ((1-m:ℝ):ℂ) = ((1-m:ℝ):ℂ) by simp]
  simp only [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,smul_smul,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow]
  linear_combination (norm := module) (1-(m:ℂ)) • e

#print axioms XuGap.SeaHopping.rotor_linear
#print axioms XuGap.SeaHopping.jump_linear
#print axioms XuGap.SeaHopping.central
#print axioms XuGap.SeaHopping.overlap_normal
#print axioms XuGap.SeaHopping.jump_commutes
#print axioms XuGap.SeaHopping.rotor_center
#print axioms XuGap.SeaHopping.rotor_center_star
#print axioms XuGap.SeaHopping.rotor_jump
#print axioms XuGap.SeaHopping.raw_growth

end XuGap.SeaHopping
