import SeaRoster.Sampling

/-! An integrable majorant pays for the supremum without measurability of the choosing rule. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoster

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
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι) (F : Ω → ι → Row r.geometry.n)
variable {t b D P M : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hb : 0 < b) (hD : 0 ≤ D)
variable (cap : ∀ w, massSq r I (F w) ≤ D)
def Covers (t b : ℝ) (j s : ℕ) (A : Ω → ℝ) : Prop :=
  ∀ w, tab r (U w) I (F w) t b j s ≤ A w

def Paid (t b : ℝ) (j s : ℕ) (M : ℝ) : Prop :=
  ∃ A : Ω → ℝ, Integrable A μ ∧ (∫ w, A w ∂μ) ≤ M * SeaZero.volume r t ∧
    Covers r U I F t b j s A

include ht hu hb hD cap in
theorem paid (src : Grant r μ U I F t P) (s : ℕ) :
    Paid r μ U I F t b (s+2) s (markup s D (tariff D b)*P) := by
  obtain ⟨A,i,q,w⟩ := src
  have m := markup_nn s hD (tariff_nn hD hb)
  refine ⟨_,i.const_mul (markup s D (tariff D b)),?_,fun z =>
    (first_moment r (U z) I (F z) ht hu hb (cap z) s).trans
      (mul_le_mul_of_nonneg_left (w z) m)⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left q m

omit [MeasurableSpace Ω] in
include ht hu in
theorem common_max {A : Ω → ℝ} {j s : ℕ} (v : Covers r U I F t b j s A) (w : Ω) :
    greatest r (U w) I (F w) t b j s ≤ ENNReal.ofReal (A w) :=
  (greatest_bound r (U w) I (F w) ht hu b j s).trans (ENNReal.ofReal_le_ofReal (v w))

omit [MeasurableSpace Ω] in
include ht hu in
theorem selected {A : Ω → ℝ} {j s : ℕ} (v : Covers r U I F t b j s A) (w : Ω)
    (G : Selection r (U w) I (F w) j) :
    PathBound t (A w) (1+3*j) (rawTotal r (U w) I (F w) G b s) :=
  inflate (total_path r _ I _ ht hu G b s) (v w)

#print axioms XuGap.SeaRoster.Covers
#print axioms XuGap.SeaRoster.Paid
#print axioms XuGap.SeaRoster.paid
#print axioms XuGap.SeaRoster.common_max
#print axioms XuGap.SeaRoster.selected

end XuGap.SeaRoster
