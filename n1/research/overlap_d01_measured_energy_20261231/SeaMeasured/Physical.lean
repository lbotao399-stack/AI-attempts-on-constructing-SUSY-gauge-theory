import SeaMeasured.Measured

/-! The only partition function input is the original upper bound at the full probe. -/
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
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι)
variable (F : Ω → ι → Row r.geometry.n)
variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable {t D R H P K η τ a : ℝ}
variable (ht : 0 < t) (hu : t ≤ 1)
variable (T : ι → ℝ) {w : ℝ}
variable (top : probeMass r τ ≤ 1)
  (src : Budget r (probeMass r τ) (costAt K w τ))

include law top src in
theorem half_probe (h : ∀ i ∈ I, Price r μ U (probe r τ) (fun z => F z i) (r.spacing*T i))
    (q : (∑ i ∈ I, T i) ≤ P) (hd : 0 ≤ D) (d : D ≤ P) (hk : 0 ≤ K)
    (hw : w ≤ Real.exp (-2*τ)) (hp : 0 ≤ τ) :
    ∃ A B : Ω → ℝ, Integrable A μ ∧ Integrable B μ ∧
      (∫ z, A z ∂μ) / SeaZero.volume r (probe r τ) ≤ r.spacing*P ∧
      (∫ z, B z ∂μ) / SeaZero.volume r 0 ≤
        (2+10*K)*(r.spacing*P)*Real.exp (-τ) ∧
      Covers r U I F (probe r τ) (r.spacing*D) A B := by
  obtain ⟨x,l⟩ := probe_between r τ
  have sb : Budget r (probe r τ) (costAt K w τ) := (volume_order r x.le l.le top).trans src
  have c := exponential_budget hk hw sb
  have g := measured r μ U I F law x (l.le.trans top) T h r.spacing_pos.le q hd d
    (Real.exp_pos (-τ)) (Real.exp_le_one_iff.mpr (by linarith)) (by positivity) c
  rwa [show 2+5*(2*K) = 2+10*K by ring] at g

#print axioms XuGap.SeaMeasured.half_probe

end XuGap.SeaMeasured
