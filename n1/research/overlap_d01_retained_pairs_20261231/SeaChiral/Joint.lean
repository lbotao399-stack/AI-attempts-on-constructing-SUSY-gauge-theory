import SeaChiral.Pair
import SeaChiral.Bills
import SeaChiral.Envelope

/-! Common cost for fixed and varying vacuum divisors. -/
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
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι)
variable (σ : ι → ℝ) (F : Ω → ι → Row r.geometry.n)
variable {t a R : ℝ} {M : ι → ℝ} {b : ℂ}
variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable (h : Inputs r μ U I σ F t a R M b)

def adjusted (t a D η : ℝ) (w : Ω) :=
  pathBill r U I F t a D η w + increment r 0 t * constantBill r U I F t a D w

include law h

theorem combined_integral (D : ℝ) {η : ℝ} (hp : 0 < η) :
    Integrable (adjusted r U I F t a D η) μ ∧
    (∫ w, adjusted r U I F t a D η w ∂μ) ≤
      (D/η + D/2 + ∑ i ∈ I, M i) * (SeaZero.volume r t - SeaZero.volume r 0) +
        2*η * (∑ i ∈ I, M i) * SeaZero.volume r t := by
  obtain ⟨j,e⟩ := path_integral r μ U I σ F law h D hp
  obtain ⟨k,f⟩ := constant_integral r μ U I σ F law h D
  have q := (fraction_range r (show (0:ℝ) ≤ 0 from le_rfl) h.active.le h.unit).1
  refine ⟨j.add (k.const_mul _),?_⟩
  unfold adjusted
  rw [integral_add j (k.const_mul _),integral_const_mul]
  apply le_trans (add_le_add e (mul_le_mul_of_nonneg_left f q))
  apply le_of_eq
  rw [increment]
  field_simp [(normalizer r h.active h.unit).ne']
  ring

#print axioms XuGap.SeaChiral.adjusted
#print axioms XuGap.SeaChiral.combined_integral

end XuGap.SeaChiral
