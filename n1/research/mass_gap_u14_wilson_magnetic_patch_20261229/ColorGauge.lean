import WilsonPatch.GaugeLaw

/-!
# Centrality of the original collar and gauge invariance of all magnetic faces
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open scoped Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 Mat2 fundamental traceReal
  cutoffBump collar gaugeHaar linkMeasure plaquetteWeight)
open XuGap.ActualU1GaugeAdmissionU01 (fund_norm_one fundamental_chord_sq fund_inv fund_mul)
open XuGap.ActualU1GaugeContinuityU01 (fundamental_continuous cutoffBump_continuous)
open XuGap.ActualU2GaugeMass (collar_identity_positive)


theorem trace_color (g u : SU2) :
    traceReal (fundamental (g*u*g⁻¹)) = traceReal (fundamental u) := by
  unfold traceReal
  rw [fund_mul,Matrix.trace_mul_comm,←fund_mul,inv_mul_cancel_left]

theorem bump_color (g u : SU2) : bump (g*u*g⁻¹) = bump u := by
  simp only [bump,cutoffBump,trace_color]

theorem bump_integral (u : SU2) :
    collar (fundamental u) = ∫ v, bump v * bump (u⁻¹*v) ∂gaugeHaar := by
  simp only [collar,bump,fund_mul,fund_inv]

theorem collar_color (g u : SU2) :
    collar (fundamental (g*u*g⁻¹)) = collar (fundamental u) := by
  let t := g*u*g⁻¹
  let f (v : SU2) := bump v * bump (t⁻¹*v)
  have c : Continuous bump := cutoffBump_continuous.comp fundamental_continuous
  have d : Continuous f := c.mul (c.comp (continuous_const.mul continuous_id))
  rw [bump_integral,bump_integral]
  change (∫ v, f v ∂gaugeHaar) = _
  rw [←direct_mean d g g⁻¹]
  have e (v : SU2) : t⁻¹*(g*v*g⁻¹) = g*(u⁻¹*v)*g⁻¹ := by unfold t;group
  simp only [f,e,bump_color]

theorem weight_color (β : ℝ) (g u : SU2) :
    plaquetteWeight β (fundamental (g*u*g⁻¹)) = plaquetteWeight β (fundamental u) := by
  rw [plaquetteWeight,plaquetteWeight,trace_color,collar_color]

theorem gauge_color {n : ℕ} [NeZero n] (β : ℝ) (g : Sites n) (A : Config n) :
    twistedGauge β (changeFrame (transitions n) g A) = twistedGauge β A := by
  rw [←magnetic_density,←magnetic_density,jointGauge,jointGauge]
  apply Finset.prod_congr rfl
  intro f _
  unfold smoothed uniformPlane
  by_cases h : f.2.1 < f.2.2
  · rw [magnetic_frame A g f h.ne,weight_color]
  simp only [if_neg h]

#print axioms XuGap.MagneticGrid.WilsonPatch.trace_color
#print axioms XuGap.MagneticGrid.WilsonPatch.bump_color
#print axioms XuGap.MagneticGrid.WilsonPatch.bump_integral
#print axioms XuGap.MagneticGrid.WilsonPatch.collar_color
#print axioms XuGap.MagneticGrid.WilsonPatch.weight_color
#print axioms XuGap.MagneticGrid.WilsonPatch.gauge_color

end XuGap.MagneticGrid.WilsonPatch
