import WeightedTree.Rows

/-! Conjugation preserves the trace, the cutoff bump and the original two-bump Haar convolution. The right translation follows from normalized Haar uniqueness. -/
namespace XuGap.WeightedTree
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open B7ActualOldPhysicalConjugation B7ActualOldPhysicalColorGauge
open MeasureTheory
open scoped Matrix
variable {n : ℕ} [NeZero n] (g : Site n → SU2) (U : Config n) (β m : ℝ)
open ActualU1GaugeAdmissionU01
open ActualU1GaugeContinuityU01

theorem trace (s v : SU2) :
    traceReal (fundamental (s*v*s⁻¹)) = traceReal (fundamental v) := by
  rw [fund_mul,fund_mul,traceReal,Matrix.trace_mul_comm,← mul_assoc,← fund_mul,inv_mul_cancel]
  change (Matrix.trace ((1:Mat2)*fundamental v)).re = _
  rw [one_mul]
  rfl

theorem bump (s v : SU2) :
    cutoffBump (fundamental (s*v*s⁻¹)) = cutoffBump (fundamental v) := by
  simp only [cutoffBump,trace]

theorem collar_move (s u : SU2) :
    collar (fundamental (s*u*s⁻¹)) = collar (fundamental u) := by
  have h := TreePaths.translate s s
  let F : SU2 → ℝ := fun v =>
    cutoffBump (fundamental v)*cutoffBump (star (fundamental (s*u*s⁻¹))*fundamental v)
  have b : Continuous F := (cutoffBump_continuous.comp fundamental_continuous).mul
    (cutoffBump_continuous.comp (continuous_const.mul fundamental_continuous))
  have eq : (∫ v, F v ∂gaugeHaar) = ∫ v, F (s*v*s⁻¹) ∂gaugeHaar := by
    have e := integral_map (μ:=gaugeHaar) h.measurable.aemeasurable b.aestronglyMeasurable
    rw [h.map_eq] at e
    exact e
  refine eq.trans ?_
  apply integral_congr_ae
  filter_upwards [] with v
  unfold F
  rw [bump,← fund_inv,← fund_mul,show (s*u*s⁻¹)⁻¹*(s*v*s⁻¹) = s*(u⁻¹*v)*s⁻¹ by group,
    bump,fund_mul,fund_inv]

theorem weight (s u : SU2) :
    plaquetteWeight β (fundamental (s*u*s⁻¹)) = plaquetteWeight β (fundamental u) := by
  rw [plaquetteWeight,plaquetteWeight,trace,collar_move]

end
end XuGap.WeightedTree
#print axioms XuGap.WeightedTree.trace
#print axioms XuGap.WeightedTree.bump
#print axioms XuGap.WeightedTree.collar_move
#print axioms XuGap.WeightedTree.weight
