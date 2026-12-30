import SeaRecords.Spin

/-! The spin partner gives a real projected charge even for a row containing both chiralities. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRecords

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ} (h : Active β U m)
include h in
theorem hermitian_center : star (center U m * chir) = center U m * chir := by
  rw [star_mul,actual_chir_star,center_chir h,← mul_assoc,← mul_assoc,actual_chir_sq,one_mul]

include h in
theorem spin_real (f : Row n) (c : ℝ) :
    conj (piece U (center U m) f (spinRow f) c) = piece U (center U m) f (spinRow f) c := by
  rw [block_line (energy_center h),right_spin,← apply_mul (heightProjection U c) chir,
    (height_commutes (energy_chiral h) c).eq,apply_mul,adj_left,← apply_mul (center U m) chir,
    inner_conj_symm,← adj_left (center U m * chir),hermitian_center h]

variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

include hs in
theorem spin_charge_real (f : Family s) (U : Field s) (c : ℝ) :
    conj (chargeAt s f (spinFamily s f) U c) = chargeAt s f (spinFamily s f) U c := by
  by_cases he : chargeAt s f (spinFamily s f) U c = 0
  · simp [he]
  rw [charge_formula hs,spinFamily,map_mul,map_neg,Complex.conj_ofReal,spin_real (atom_active hs he)]

theorem phase_real {z : ℂ} (hz : conj z = z) : conj (phase z) = phase z := by
  by_cases h : z = 0
  · simp [phase,h]
  simp [phase,h,hz]

include hs in
theorem real_direction (f : Family s) (p : Field s × ℝ) :
    conj (direction s f (spinFamily s f) p) = direction s f (spinFamily s f) p := by
  unfold direction maximizing witness
  refine congrArg conj (phase_real ?_)
  unfold coefficient
  split
  · exact spin_charge_real hs f _ _
  · simp

#print axioms XuGap.SeaRecords.hermitian_center
#print axioms XuGap.SeaRecords.spin_real
#print axioms XuGap.SeaRecords.spin_charge_real
#print axioms XuGap.SeaRecords.phase_real
#print axioms XuGap.SeaRecords.real_direction

end XuGap.SeaRecords
