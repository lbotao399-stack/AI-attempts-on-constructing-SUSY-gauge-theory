import SeaRoster.Result

/-! The radial and real parts of the overlap complement on each native height. -/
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
def limb (U : Config n) := 1 - ActualFiniteSU2OverlapU01.overlap U

include a in
theorem energy_limb : Commute (inverseEnergy U) (limb U) :=
  (Commute.one_right _).sub_right (energy_overlap (show Active β U 1 from ⟨a,one_pos,le_rfl⟩))

include a in
theorem limb_mod :
    limb U * star (limb U) * heightProjection U c =
      ((SeaFour.rim c : ℂ)^2) • heightProjection U c := by
  have h : Active β U 1 := ⟨a,one_pos,le_rfl⟩
  rw [limb,SeaRows.complement h,sub_mul,one_mul,height_energy,← Complex.ofReal_pow,
    SeaFour.rim_sq a c.property,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]

include a in
theorem limb_real :
    (limb U + star (limb U)) * heightProjection U c =
      (2 * (SeaFour.rim c : ℂ)^2) • heightProjection U c := by
  have h : Active β U 1 := ⟨a,one_pos,le_rfl⟩
  have e : limb U + star (limb U) = limb U * star (limb U) + limb U * star (limb U) := by
    rw [limb,SeaRows.complement h,star_sub,star_one]
    have v := SeaRows.circle h
    rw [show (1:Op n) - inverseEnergy U + (1 - inverseEnergy U) =
      (1+1)-(inverseEnergy U+inverseEnergy U) by abel,← v]
    abel
  rw [e,add_mul,limb_mod a c,← add_smul,two_mul]

#print axioms XuGap.SeaSquare.limb
#print axioms XuGap.SeaSquare.energy_limb
#print axioms XuGap.SeaSquare.limb_mod
#print axioms XuGap.SeaSquare.limb_real

end XuGap.SeaSquare
