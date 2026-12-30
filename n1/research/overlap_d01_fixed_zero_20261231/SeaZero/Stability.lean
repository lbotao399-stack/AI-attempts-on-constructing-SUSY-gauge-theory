import SeaZero.Edge

/-! A common error for disk tests simultaneously controls all observation rules, even those chosen anew at each mass. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaZero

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
open SeaEndpoint
variable {m : MeasurableSpace (SU2 × ℝ)} (hm : m ≤ Prod.instMeasurableSpace)
  {μ ν : @Measure (SU2 × ℝ) Prod.instMeasurableSpace} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {a b : Fin 3} (hi : Integrable (polarity a b) μ) (hj : Integrable (polarity a b) ν)
  {δ : ℝ}

include hm hi hj

theorem visible_compare
    (h : ∀ q : Test, Measurable[Prod.instMeasurableSpace] q → (∀ z, ‖q z‖ ≤ 1) →
      ‖(∫ z, q z * polarity a b z ∂μ) - (∫ z, q z * polarity a b z ∂ν)‖ ≤ δ) :
    SeaRecords.visible μ m (polarity a b) - SeaRecords.visible ν m (polarity a b) ≤ δ := by
  let q := choosePhase μ m (polarity a b)
  have hq : Measurable[m] q := phase_meas _ _ _
  have bq : ∀ z, ‖q z‖ ≤ 1 := fun z => (SeaRecords.phase_unit μ m _ z).le
  have t := h q (hq.mono hm le_rfl) bq
  have e := (norm_sub_norm_le _ _).trans t
  have v := SeaRecords.upper hm hj hq bq
  unfold q at e
  rw [attain hm hi,Complex.norm_real,Real.norm_of_nonneg (visible_nonneg _ _ _)] at e
  exact le_trans (sub_le_sub_left v _) e

theorem visible_dist
    (h : ∀ q : Test, Measurable[Prod.instMeasurableSpace] q → (∀ z, ‖q z‖ ≤ 1) →
      ‖(∫ z, q z * polarity a b z ∂μ) - (∫ z, q z * polarity a b z ∂ν)‖ ≤ δ) :
    |SeaRecords.visible μ m (polarity a b) - SeaRecords.visible ν m (polarity a b)| ≤ δ := by
  refine abs_sub_le_iff.mpr ⟨visible_compare hm hi hj h,visible_compare hm hj hi ?_⟩
  intro q hq bq
  rw [norm_sub_rev]
  exact h q hq bq

#print axioms XuGap.SeaZero.visible_compare
#print axioms XuGap.SeaZero.visible_dist

end XuGap.SeaZero
