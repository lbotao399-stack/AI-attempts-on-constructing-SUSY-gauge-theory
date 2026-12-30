import SelectedSector.FaceCollar

/-! The translated bump is part of the exit rotation. The left
probability Haar measure is also right invariant by uniqueness. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

theorem face_right : Measure.IsMulRightInvariant gaugeHaar := by
  constructor
  intro g
  haveI : IsProbabilityMeasure (gaugeHaar.map (· * g)) :=
    isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
  exact ActualSU2HaarU01.haar_unique _

theorem trace_rotate (g u : SU2) :
    traceReal (fundamental (g*u*g⁻¹)) = traceReal (fundamental u) := by
  rw [fund_mul,fund_mul,fund_inv,traceReal,Matrix.trace_mul_comm,← mul_assoc,
    fund_unitaryL,one_mul]
  rfl

theorem bump_rotate (g u : SU2) :
    cutoffBump (fundamental (g*u*g⁻¹)) = cutoffBump (fundamental u) := by
  unfold cutoffBump
  rw [trace_rotate]

theorem collar_rotate (g u : SU2) :
    collar (fundamental (g*u*g⁻¹)) = collar (fundamental u) := by
  letI : Measure.IsMulRightInvariant gaugeHaar := face_right
  let f (v : SU2) := cutoffBump (fundamental v) *
    cutoffBump (star (fundamental (g*u*g⁻¹))*fundamental v)
  change (∫ v, f v ∂gaugeHaar) = _
  rw [← integral_mul_left_eq_self f g,← integral_mul_right_eq_self (fun v => f (g*v)) g⁻¹]
  unfold collar
  apply integral_congr_ae
  filter_upwards with v
  dsimp only [f]
  rw [← mul_assoc g v, bump_rotate,← fund_inv,← fund_mul,← fund_inv,← fund_mul,
    show (g*u*g⁻¹)⁻¹*(g*v*g⁻¹) = g*(u⁻¹*v)*g⁻¹ by group, bump_rotate]

theorem weight_rotate (g u w : SU2) (β : ℝ) :
    plaquetteWeight β (star (fundamental (g*u*g⁻¹))*fundamental (g*w*g⁻¹)) =
      plaquetteWeight β (star (fundamental u)*fundamental w) := by
  rw [← fund_inv,← fund_mul,← fund_inv,← fund_mul,
    show (g*u*g⁻¹)⁻¹*(g*w*g⁻¹) = g*(u⁻¹*w)*g⁻¹ by group]
  unfold plaquetteWeight
  rw [trace_rotate,collar_rotate]

#print axioms XuGap.SelectedSector.face_right
#print axioms XuGap.SelectedSector.trace_rotate
#print axioms XuGap.SelectedSector.bump_rotate
#print axioms XuGap.SelectedSector.collar_rotate
#print axioms XuGap.SelectedSector.weight_rotate
end XuGap.SelectedSector
