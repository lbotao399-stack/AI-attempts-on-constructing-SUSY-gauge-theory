import SeaRatio.Laws
import SeaRatio.Product

/-! Original colour law, including its factor one half. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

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
open SeaEndpoint
variable (r : FixedRegulator) (a b : Fin 3) {x y : ℝ}
  (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1)

def colouredReadings (t : ℝ) : Measure (SU2 × ℝ) := (coloured a b).prod (readings r t)

theorem joint_finite (t : ℝ) : IsFiniteMeasure (colouredReadings r a b t) := by
  haveI := coloured_finite a b
  haveI := readings_finite r t
  unfold colouredReadings
  infer_instance

theorem coloured_zero : colouredReadings r a b 0 = edgeLaw r a b := by
  rw [colouredReadings,at_zero]; rfl

theorem coloured_pos {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    colouredReadings r a b t = productLaw (tuned r t ht hu) a b := by
  rw [colouredReadings,readings,dif_pos ⟨ht,hu⟩]; rfl

include hx h hy

theorem joint_control :
    Control (colouredReadings r a b x) (colouredReadings r a b y) (increment r x y) (ceiling / 2) := by
  haveI := readings_finite r x
  haveI := readings_finite r y
  haveI := coloured_finite a b
  have e : (coloured a b).real Set.univ * ceiling = ceiling / 2 := by
    rw [Measure.real,coloured_mass,ENNReal.toReal_ofReal (by norm_num)]; ring
  exact e ▸ control_prod (reading_control r hx h hy) (coloured a b)

theorem joint_event (E : Set (SU2 × ℝ)) :
    |(colouredReadings r a b y).real E - (colouredReadings r a b x).real E| ≤
      increment r x y * (ceiling / 2) := by
  haveI := joint_finite r a b x
  haveI := joint_finite r a b y
  exact event_range (joint_control r a b hx h hy) E

theorem joint_test {q : Test} (hq : Measurable q) (bq : ∀ z, ‖q z‖ ≤ 1) :
    ‖(∫ z, q z ∂colouredReadings r a b y) -
      (∫ z, q z ∂colouredReadings r a b x)‖ ≤ increment r x y * ceiling := by
  haveI := joint_finite r a b x
  haveI := joint_finite r a b y
  have p := joint_control r a b hx h hy
  exact (disk_range p hq bq).trans (mul_le_mul_of_nonneg_left (by linarith only [p.bound]) p.lo)

#print axioms XuGap.SeaRatio.colouredReadings
#print axioms XuGap.SeaRatio.joint_finite
#print axioms XuGap.SeaRatio.coloured_zero
#print axioms XuGap.SeaRatio.coloured_pos
#print axioms XuGap.SeaRatio.joint_control
#print axioms XuGap.SeaRatio.joint_event
#print axioms XuGap.SeaRatio.joint_test

end XuGap.SeaRatio
