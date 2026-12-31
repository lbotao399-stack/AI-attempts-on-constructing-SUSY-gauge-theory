import SeaMeasured.Combine

/-! Only the outer coefficients of the paid rows may now be chosen from the history. -/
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
variable (F : ι → Ω → Row r.geometry.n) (z : ι → ℝ)
variable {f h : Ω → Row r.geometry.n} {t y : ℝ}
variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable (P : ι → ℝ) {D H η : ℝ}
theorem combine (ht : 0 < t) (hu : t ≤ 1) (h : ∀ i ∈ I, Price r μ U t (F i) (P i))
    (c : Ω → ι → ℂ) (hd : 0 ≤ D) (hq : ∀ᵐ w ∂μ, ∑ i ∈ I, ‖c w i‖^2 ≤ D)
    (eq : ∀ᵐ w ∂μ, f w = synthesis I (fun i => F i w) (c w))
    (hf : AEStronglyMeasurable (SeaChiral.cost r U t f) μ) :
    Price r μ U t f (D * ∑ i ∈ I, P i) := by
  obtain ⟨hi,p⟩ := sum_price r μ U I F P h
  have e : ∀ᵐ w ∂μ, SeaChiral.cost r U t f w ≤
      D * ∑ i ∈ I, SeaChiral.cost r U t (F i) w := by
    filter_upwards [hq,eq] with w a b
    rw [SeaChiral.cost,b]
    exact mix_norm r U I F ht hu w (c w) a
  have i : Integrable (SeaChiral.cost r U t f) μ := by
    apply (hi.const_mul D).mono' hf
    filter_upwards [e] with w a
    rw [Real.norm_of_nonneg (cost_nonneg r U ht hu w)]
    exact a
  have b := integral_mono_ae i (hi.const_mul D) e
  rw [integral_const_mul] at b
  exact ⟨i,(b.trans (mul_le_mul_of_nonneg_left p hd)).trans (le_of_eq (mul_assoc _ _ _).symm)⟩

#print axioms XuGap.SeaMeasured.combine

end XuGap.SeaMeasured
