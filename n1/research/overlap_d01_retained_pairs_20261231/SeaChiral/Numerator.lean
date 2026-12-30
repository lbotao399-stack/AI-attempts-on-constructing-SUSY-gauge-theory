import SeaIsotropy.Result

/-! After the squared height is cleared the centered inverse has an affine numerator. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaChiral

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
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}
variable (ax : Active β U x) (ay : Active β U y) (h : x ≤ y)
variable (px : 0 ≤ (vacuum U x).re) (py : 0 ≤ (vacuum U y).re)

include ax in
theorem numerator (c : ℝ) :
    (SeaRows.cost x c : ℂ) • (center U x * heightProjection U c) =
      (1 - overlap U) * star (overlap U) * heightProjection U c +
        ((x * (1-c^2) : ℝ) : ℂ) • heightProjection U c := by
  have q : (SeaRows.cost x c : ℂ) • (raw U x * heightProjection U c) =
        star (massive U x) * heightProjection U c := by
    rw [← mul_smul_comm,← mass_height ax,
      show star (massive U x) * massive U x = massive U x * star (massive U x) from by
        rw [mass_split,star_add,star_smul,show star (x:ℂ) = x from by simp,star_sub,star_one]
        simp only [add_mul,mul_add,mul_smul_comm,smul_mul_assoc,sub_mul,mul_sub,
          one_mul,mul_one,actual_overlap_normal β U ax.1]
        module,
      ← mul_assoc (raw U x),← mul_assoc (raw U x),left_inverse ax,one_mul]
  rw [← center_order ax,mul_assoc,← mul_smul_comm,q,
    mass_split,star_add,star_smul,show star (x:ℂ) = x from by simp,add_mul,smul_mul_assoc,mul_add,
    mul_smul_comm,← mul_assoc,← mul_assoc,complement ax,sub_mul 1 (inverseEnergy U),one_mul,height_energy,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,smul_sub,mul_smul]
  module

include ax ay in
theorem affine (c : ℝ) :
    (SeaRows.cost y c : ℂ) • (center U y * heightProjection U c) -
    (SeaRows.cost x c : ℂ) • (center U x * heightProjection U c) =
        (((y-x) * (1-c^2) : ℝ) : ℂ) • heightProjection U c := by
  rw [numerator ay,numerator ax,add_sub_add_left_eq_sub,← sub_smul,
    ← Complex.ofReal_sub,sub_mul]

#print axioms XuGap.SeaChiral.numerator
#print axioms XuGap.SeaChiral.affine

end XuGap.SeaChiral
