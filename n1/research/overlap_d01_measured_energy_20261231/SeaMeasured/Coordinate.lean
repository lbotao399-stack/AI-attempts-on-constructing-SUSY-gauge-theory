import SeaMeasured.Integrate

/-! The actual gauge marginal pays for arbitrary endpoint rotations in a fixed block. -/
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
include law in
theorem diagonal {E : Finset (Slot r.geometry.n)} (ht : 0 < t) (u : t < y) (hy : y ≤ 1)
    (hf : Integrable (SeaChiral.cost r U t f) μ)
    (q : ∀ᵐ w ∂μ, ‖col (f w)‖ ≤ 1 ∧ Confined E (f w)) :
    (∫ w, SeaChiral.cost r U t f w ∂μ) ≤ E.card * capacity r t y := by
  have p := aggregate_integrable r E unitRow ht (u.le.trans hy)
  have i : Integrable (fun w => SeaIsotropy.aggregate r E unitRow t (U w)) μ :=
    (law.integrable_comp p.aestronglyMeasurable).mpr p
  apply (integral_mono_ae hf i (q.mono fun w hw =>
    supported_energy r ht (u.le.trans hy) (U w) hw.1 hw.2)).trans
  have a := aggregate_bill r E unitRow ht u hy
  rw [slot_mass] at a
  have m : Integrable (SeaIsotropy.aggregate r E unitRow t) (Measure.map U μ) := by
    rw [law.map_eq]
    exact p
  rw [← integral_map law.measurable.aemeasurable m.aestronglyMeasurable,law.map_eq]
  exact a

theorem gram_mean (ht : 0 < t) (hu : t ≤ 1)
    (hf : Integrable (SeaChiral.cost r U t f) μ)
    (hh : Integrable (SeaChiral.cost r U t h) μ)
    (hi : Integrable (gram r U t f h) μ) :
    (∫ w, gram r U t f h w ∂μ) ≤
      ((∫ w, SeaChiral.cost r U t f w ∂μ) + (∫ w, SeaChiral.cost r U t h w ∂μ))/2 := by
  have q := integral_mono hi ((hf.add hh).div_const 2)
    (show gram r U t f h ≤ _ from fun w => gram_upper r U ht hu w)
  simpa only [Pi.add_apply,integral_div,integral_add hf hh] using q

#print axioms XuGap.SeaMeasured.diagonal
#print axioms XuGap.SeaMeasured.gram_mean

end XuGap.SeaMeasured
