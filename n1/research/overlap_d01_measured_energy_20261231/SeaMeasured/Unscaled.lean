import SeaMeasured.Restore
import SeaMeasured.Contacts

/-! The sign of the unit term follows from the order in the original two-letter word. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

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
variable (r : FixedRegulator) (f k : Row r.geometry.n) (U : r.gaugeConfig) (c : ℝ) {m : ℝ}
def originalWord (m : ℝ) : ℂ :=
  (gaugeDensity r.beta U : ℂ) *
    fieldWord U m 2 ![f ᵥ* heightProjection U c,partnerRow k]

theorem unit_read :
    piece U 1 f (partnerRow k) c = contactAt U f k c := by
  rw [piece,mul_one,line_inner,mate_conjugate,contactAt,project_inner]

theorem at_mass (hm : 0 < m) (hu : m ≤ 1) :
    originalWord r f k U c m =
      physical r U (fun x => value r f k U x c) (-contactAt U f k c) m := by
  rw [originalWord,physical,scaledAt,traceAt,value_eq,order_two]
  by_cases h : gaugeDensity r.beta U = 0
  · simp [h,density]
  have a : Active r.beta U m := ⟨h,hm,hu⟩
  have e : ((density r m U : ℝ):ℂ) = (gaugeDensity r.beta U:ℂ) * vacuum U m := by
    have p : ((vacuum U m).re : ℂ) = vacuum U m := by
      apply Complex.ext
      · rfl
      · rw [Complex.ofReal_im,ActualU2VacuumSign.vacuum_im_zero _ U h]
    rw [density,Complex.ofReal_mul,p]
  rw [← marked_left a,marked,if_pos rfl,unit_read,actual_slice a,e]
  ring

#print axioms XuGap.SeaMeasured.originalWord
#print axioms XuGap.SeaMeasured.unit_read
#print axioms XuGap.SeaMeasured.at_mass

end XuGap.SeaMeasured
