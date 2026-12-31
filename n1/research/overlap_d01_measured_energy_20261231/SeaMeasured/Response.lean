import SeaMeasured.Coordinate
import SeaMeasured.Roots

/-! Two signed tests and endpoint support. The diagonal estimates are conclusions. -/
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
structure Tests (t J B : ℝ) : Prop where
  integrable : FiniteGram r μ U I F t
  endpoints : ∀ i ∈ I, ∃ E : Finset (Slot r.geometry.n), (E.card : ℝ) ≤ J ∧
    ∀ᵐ w ∂μ, ‖col (F i w)‖ ≤ 1 ∧ Confined E (F i w)
  offRoot : ∀ i ∈ I, ∀ j ∈ I, o i ≠ o j → t * entry r μ U F t i j = 0
  far : ∀ i ∈ I, ∀ j ∈ I, o i = o j → ¬near i j → t * entry r μ U F t i j ≤ B

variable (d : Tests r μ U I F o near t J B)
include law d

theorem single_end (ht : 0 < t) (u : t < y) (hy : y ≤ 1) (i : ι) (hi : i ∈ I) :
    (∫ w, SeaChiral.cost r U t (F i) w ∂μ) ≤ J * capacity r t y := by
  obtain ⟨E,hE,p⟩ := d.endpoints i hi
  have c : 0 ≤ capacity r t y := div_nonneg
    (sub_nonneg.mpr (volume_order r ht.le u.le hy)) (scaleD_pos r ht u).le
  exact (diagonal r μ U law ht u hy (finite_diagonal r μ U I F d.integrable i hi) p).trans
    (mul_le_mul_of_nonneg_right hE c)

theorem price_entry (ht : 0 < t) (u : t < y) (hy : y ≤ 1) (hb : 0 ≤ B)
    (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) :
    entry r μ U F t i j ≤ major o near (J * capacity r t y) (B/t) i j := by
  have q := div_nonneg hb ht.le
  by_cases a : o i = o j
  · by_cases e : near i j
    · simp only [major,a,e,and_self,ite_true]
      have x := finite_diagonal r μ U I F d.integrable
      apply (gram_mean r μ U ht (u.le.trans hy) (x i hi) (x j hj)
        (d.integrable i hi j hj)).trans
      have p := single_end r μ U I F law o near d ht u hy
      linarith only [p i hi,p j hj,q]
    · simpa [major,a,e] using
        (le_div_iff₀' ht).mpr (d.far i hi j hj a e)
  · have h := (mul_eq_zero.mp (d.offRoot i hi j hj a)).resolve_left ht.ne'
    simp [major,a,h]

#print axioms XuGap.SeaMeasured.Tests
#print axioms XuGap.SeaMeasured.single_end
#print axioms XuGap.SeaMeasured.price_entry

end XuGap.SeaMeasured
