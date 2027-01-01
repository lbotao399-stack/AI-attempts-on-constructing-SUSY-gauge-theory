import SeaIsotropy.Reading

/-! One upper integral for the complete Borel spectator packet of two measurable field-dependent rows. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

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
variable (r : FixedRegulator) (f k : Family (bare r)) (q : Spectator (bare r))
variable {x z t y R e : ℝ} (hx : x ∈ Set.Icc 0 t) (hz : z ∈ Set.Icc 0 t)
variable (mf : Measurable f) (hf : ∀ U, ‖col (f U)‖ ≤ 1) (mk : Measurable k) (bk : ∀ U, ‖col (k U)‖ ≤ 1)
    (mq : Measurable q) (bq : ∀ w, ‖q w‖ ≤ 1)
include hx hz bk bq in
theorem packet_change (U : r.gaugeConfig) :
    ‖packetAt r f k q z U - packetAt r f k q x U‖ ≤
      change r t (f U) U (one_row (k U) (bk U) hx hz) := by
  rw [packet_sum,packet_sum,← Finset.sum_sub_distrib,change]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro c _
  rw [← mul_sub,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (bq (U,c))


include hx hz mf hf mk bk mq bq in
theorem test_bound {W : r.gaugeConfig → ℝ} (iw : Integrable W (linkMeasure r.geometry.n))
    (hw : ∀ U, ∀ p : Choice U t, change r t (f U) U p ≤ W U) :
    ‖reading r f k q z - reading r f k q x‖ ≤
      (∫ U, W U ∂linkMeasure r.geometry.n) / SeaZero.volume r 0 := by
  have i := packet_integrable r f k q mf hf mk bk mq bq
  rw [reading,reading,← sub_div,norm_div,Complex.norm_real,Real.norm_of_nonneg (volume_pos r).le,
    amount,amount,← integral_sub (i z) (i x)]
  apply div_le_div_of_nonneg_right _ (volume_pos r).le
  apply norm_integral_le_of_norm_le iw
  exact Eventually.of_forall fun U => (packet_change r f k q hx hz bk bq U).trans (hw U _)

#print axioms XuGap.SeaIsotropy.packet_change
#print axioms XuGap.SeaIsotropy.test_bound

end XuGap.SeaIsotropy
