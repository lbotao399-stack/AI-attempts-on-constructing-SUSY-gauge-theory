import SeaRecords.Recorded

/-! Height projections preserve chirality. On each projected line the adjoint price has one sign even before summing over heights. -/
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

theorem mate_conjugate (f : Row n) : mate (partnerRow f) = dual f := by
  have e : col (partnerRow f) = act charge (dual f) := rfl
  rw [mate,e,← apply_mul,neg_mul,charge_square,neg_neg,apply_one]

include h in
theorem energy_chiral : Commute (inverseEnergy U) chir := by
  have e : star (overlap U) * chir = chir * overlap U := by
    rw [actual_overlap_star β U h.1,mul_assoc,actual_chir_sq,mul_one]
  have d : chir * star (overlap U) = overlap U * chir := by
    rw [actual_overlap_star β U h.1,← mul_assoc,← mul_assoc,actual_chir_sq,one_mul]
  change star (overlap U) * overlap U * chir = chir * (star (overlap U) * overlap U)
  rw [actual_overlap_normal β U h.1,mul_assoc,e,← mul_assoc,← d,mul_assoc,
    actual_overlap_normal β U h.1]

include h in
theorem projected_weyl {x : Vec n} {σ : ℝ} (hx : Weyl x σ) (c : ℝ) :
    Weyl (act (heightProjection U c) x) σ := by
  refine ⟨hx.1,?_⟩
  rw [← apply_mul,← (height_commutes (energy_chiral h) c).eq,apply_mul,hx.2,map_smul]

include h in
theorem projected_real (f : Row n) (c : ℝ) :
    (piece U (center U m) f (partnerRow f) c).re =
      m * ‖act (star (center U m)) (act (heightProjection U c) (dual f))‖ ^ 2 := by
  rw [block_line (energy_center h),mate_conjugate,adj_left,real_diagonal h]

include h in
theorem projected_signed {f : Row n} {σ : ℝ} (hx : Weyl (dual f) σ) (c : ℝ) :
    (σ:ℂ) * piece U (center U m) f (spinRow f) c =
      ((m * ‖act (star (center U m)) (act (heightProjection U c) (dual f))‖ ^ 2 : ℝ):ℂ) := by
  have hh : (σ:ℂ) * σ = 1 := by exact_mod_cast (by simpa [pow_two] using hx.1 : σ*σ=1)
  rw [block_line (energy_center h),right_spin,hx.2,map_smul,inner_smul_right,
    ← mul_assoc,hh,one_mul,adj_left,weyl_scalar h (projected_weyl h hx c)]

#print axioms XuGap.SeaRecords.mate_conjugate
#print axioms XuGap.SeaRecords.energy_chiral
#print axioms XuGap.SeaRecords.projected_weyl
#print axioms XuGap.SeaRecords.projected_real
#print axioms XuGap.SeaRecords.projected_signed

end XuGap.SeaRecords
