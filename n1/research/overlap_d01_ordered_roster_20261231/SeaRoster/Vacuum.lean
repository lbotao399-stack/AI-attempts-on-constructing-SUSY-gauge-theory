import SeaRoster.Normalization

/-! The measured endpoint and the varying normalization use different budgets. -/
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
variable {j s : ℕ} (G : ∀ w, Selection r (U w) I (F w) j)
variable (meas : ∀ x ∈ Set.Icc 0 t, AEStronglyMeasurable
  (fun w => rawTotal r (U w) I (F w) (G w) b s x) μ)
include ht hu meas in
theorem sea_endpoint (v : Paid r μ U I F t b j s M) :
    ‖(∫ w, response r U I F G b s w t ∂μ) / (SeaZero.volume r t:ℂ)‖ ≤ M :=
  (in_sea r μ U I F ht hu G meas v).size _ ⟨ht.le,le_rfl⟩

variable {w K τ : ℝ}

theorem moving_probe (top : probeMass r τ ≤ 1)
    (src : Budget r (probeMass r τ) (costAt K w τ)) (hk : 0 ≤ K)
    (hw : w ≤ Real.exp (-2*τ)) (hp : 0 ≤ M)
    (m : ∀ x ∈ Set.Icc (0:ℝ) (probe r τ),
      AEStronglyMeasurable (fun z => response r U I F G b s z x) μ)
    (v : Paid r μ U I F (probe r τ) b j s M) :
    PathBound (probe r τ) (M*(1+2*K*Real.exp (-τ)^2)) (2+3*j)
      (SeaFour.observed r μ (response r U I F G b s)) := by
  obtain ⟨x,l⟩ := probe_between r τ
  have h := exponential_budget hk hw
    (show Budget r (probe r τ) (costAt K w τ) from (volume_order r x.le l.le top).trans src)
  exact moving r μ U I F x (l.le.trans top) G m v hp h

#print axioms XuGap.SeaRoster.sea_endpoint
#print axioms XuGap.SeaRoster.moving_probe

end XuGap.SeaRoster
