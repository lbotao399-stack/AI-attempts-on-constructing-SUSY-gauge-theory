import SeaMeasured.Response

/-! The radius multiplies the squared counting cost across all roots together. -/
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
variable (g : Geometry I o near M N) (d : Tests r μ U I F o near t J B)
include law g d

theorem paths (ht : 0 < t) (u : t < y) (hy : y ≤ 1)
    (hz : ∀ i ∈ I, 0 ≤ z i) (hj : 0 ≤ J) (hb : 0 ≤ B) :
    (∫ w, SeaChiral.cost r U t (cluster r I F z) w ∂μ) ≤
      (∑ i ∈ I, z i ^ 2) * (M * (J * capacity r t y) + N * (B / t)) := by
  have c : 0 ≤ capacity r t y := div_nonneg
    (sub_nonneg.mpr (volume_order r ht.le u.le hy)) (scaleD_pos r ht u).le
  have a := mul_nonneg hj c
  have b := div_nonneg hb ht.le
  rw [compute_cluster r μ U I F z d.integrable]
  exact schur I z _ _ hz (price_entry r μ U I F law o near d ht u hy hb)
    (fun i _ j _ => major_nn o near a b i j) (major_symm I o near g)
    (major_sum I o near g a b)

#print axioms XuGap.SeaMeasured.paths

end XuGap.SeaMeasured
