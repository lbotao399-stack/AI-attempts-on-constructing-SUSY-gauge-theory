import SeaSquare.Branch

/-! Charge symmetry and commutation in every radial branch. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSquare

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
variable (c : Colour U)
include a in
theorem limb_charge : (limb U)ᵀ * ActualFiniteSU2OverlapU01.charge = ActualFiniteSU2OverlapU01.charge * limb U := by
  rw [limb,Matrix.transpose_sub,Matrix.transpose_one,sub_mul,one_mul,
    actual_overlap_charge_bilinear β U a,mul_sub,mul_one]

include a in
theorem branch_charge (h : ℝ) : (branch U h)ᵀ * ActualFiniteSU2OverlapU01.charge = ActualFiniteSU2OverlapU01.charge * branch U h := by
  rw [branch,Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_smul,
    Matrix.transpose_one,smul_mul_assoc,add_mul,limb_charge a,smul_mul_assoc,one_mul,
    mul_smul_comm,mul_add,mul_smul_comm,mul_one]

include a in
theorem energy_branch (h : ℝ) : Commute (inverseEnergy U) (branch U h) :=
  ((energy_limb a).add_right ((Commute.one_right _).smul_right _)).smul_right _

include ax in
theorem branch_raw (h : ℝ) : Commute (branch U h) (SeaRows.raw U x) :=
  (((Commute.one_left _).sub_left (overlap_raw ax)).add_left
    ((Commute.one_left _).smul_left _)).smul_left _

def splitRoot (U : Config n) : Op n :=
  ∑ h ∈ spectrumRows U, heightProjection U h * branch U h

include a in
theorem split_charge : (splitRoot U)ᵀ * ActualFiniteSU2OverlapU01.charge = ActualFiniteSU2OverlapU01.charge * splitRoot U := by
  rw [splitRoot,Matrix.transpose_sum,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ =>
    height_charge (show Active β U 1 from ⟨a,one_pos,le_rfl⟩) h
      (energy_branch a h) (branch_charge a h)

include ax in
theorem split_raw : Commute (splitRoot U) (SeaRows.raw U x) := by
  unfold Commute SemiconjBy
  rw [splitRoot,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ =>
    ((height_commutes (energy_raw ax) h).mul_left (branch_raw ax h)).eq

#print axioms XuGap.SeaSquare.limb_charge
#print axioms XuGap.SeaSquare.branch_charge
#print axioms XuGap.SeaSquare.energy_branch
#print axioms XuGap.SeaSquare.branch_raw
#print axioms XuGap.SeaSquare.splitRoot
#print axioms XuGap.SeaSquare.split_charge
#print axioms XuGap.SeaSquare.split_raw

end XuGap.SeaSquare
