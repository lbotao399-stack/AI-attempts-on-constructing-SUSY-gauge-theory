import SeaMeasured.Word
import SeaMeasured.Response

/-! A direct constructor from the ordered source estimates, including the null support. -/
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
variable {κ : Type*} (o : ι → κ) (near : ι → ι → Prop)
variable {A B J M N : ℝ}
theorem from_words (ht : 0 < t) (hu : t ≤ 1) {σ : ℝ}
    (weyl : ∀ i ∈ I, ∀ᵐ w ∂μ, Weyl (dual (F i w)) σ)
    (finite : ∀ i ∈ I, ∀ j ∈ I, Integrable (word r U t σ (F i) (F j)) μ)
    (support : ∀ i ∈ I, ∃ E : Finset (Slot r.geometry.n), (E.card : ℝ) ≤ J ∧
      ∀ᵐ w ∂μ, ‖col (F i w)‖ ≤ 1 ∧ Confined E (F i w))
    (off : ∀ i ∈ I, ∀ j ∈ I, o i ≠ o j → (∫ w, word r U t σ (F i) (F j) w ∂μ) = 0)
    (far : ∀ i ∈ I, ∀ j ∈ I, o i = o j → ¬near i j →
      (∫ w, word r U t σ (F i) (F j) w ∂μ) ≤ B) :
    Tests r μ U I F o near t J B := by
  refine ⟨fun i hi j hj => gram_finite r μ U ht hu (weyl i hi) (weyl j hj) (finite i hi j hj),
    support,?_,?_⟩
  · intro i hi j hj e
    rw [← ordered r μ U F ht hu i j (weyl i hi) (weyl j hj)]
    exact off i hi j hj e
  · intro i hi j hj e p
    rw [← ordered r μ U F ht hu i j (weyl i hi) (weyl j hj)]
    exact far i hi j hj e p

#print axioms XuGap.SeaMeasured.from_words

end XuGap.SeaMeasured
