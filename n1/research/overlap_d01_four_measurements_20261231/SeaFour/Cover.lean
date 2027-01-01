import SeaFour.Schedule
import SeaFour.Grant

/-! A single integrable majorant outside all adaptive choices. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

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
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι κ : Type*} (I : Finset ι) (J : Finset κ)
variable (F : Ω → ι → Row r.geometry.n) (H : Ω → κ → Row r.geometry.n)
variable {t D R P Q M a : ℝ} (ht : 0 < t) (hu : t ≤ 1)
def CoversFour (t D : ℝ) (A : Ω → ℝ) : Prop :=
  ∀ w, 0 ≤ A w ∧ maximum r (U w) I J (F w) (H w) t D ≤ ENNReal.ofReal (A w) ∧
    ∀ p : Panel (U w) I J t D, invoice r (U w) I J (F w) (H w) p ≤ A w

def UniformFour (t D P : ℝ) : Prop :=
  ∃ A : Ω → ℝ, Integrable A μ ∧ (∫ w, A w ∂μ) ≤ P * SeaZero.volume r t ∧
    CoversFour r U I J F H t D A

include ht hu in
theorem joint_grant (hD : 0 ≤ D) (hR : 0 < R) (p : Grant r μ U I F t P)
    (q : Grant r μ U J H t Q) :
    UniformFour r μ U I J F H t D (D * (1/R * P + R * Q)) := by
  obtain ⟨A,i,e,z⟩ := p
  obtain ⟨B,j,f,y⟩ := q
  have k := i.const_mul (1/R)
  have g := j.const_mul R
  have u : 0 ≤ 1/R := by positivity
  refine ⟨fun w => D * (1/R * A w + R * B w), (k.add g).const_mul D,?_,?_⟩
  · rw [integral_const_mul,integral_add k g,integral_const_mul,integral_const_mul,
      mul_assoc,add_mul,mul_assoc,mul_assoc R]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left e u)
      (mul_le_mul_of_nonneg_left f hR.le)) hD
  intro w
  have l := maximum_bound r (U w) I J (F w) (H w) ht hu hD hR
  have d : 0 ≤ A w := (power_nn r (U w) ht hu I (F w)).trans (z w)
  have m : 0 ≤ B w := (power_nn r (U w) ht hu J (H w)).trans (y w)
  have step : common r (U w) I J (F w) (H w) t D R ≤ D * (1/R * A w + R * B w) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (z w) u)
      (mul_le_mul_of_nonneg_left (y w) hR.le)) hD
  exact ⟨by positivity,l.trans (ENNReal.ofReal_le_ofReal step),fun p =>
    (joint_cost r (U w) I J (F w) (H w) ht hu hD hR p).trans step⟩

#print axioms XuGap.SeaFour.CoversFour
#print axioms XuGap.SeaFour.UniformFour
#print axioms XuGap.SeaFour.joint_grant

end XuGap.SeaFour
