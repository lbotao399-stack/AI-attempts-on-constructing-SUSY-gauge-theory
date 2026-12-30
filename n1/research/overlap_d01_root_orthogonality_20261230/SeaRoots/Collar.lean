import SeaRoots.Measure

/-! The regulated density is invariant, including the original convolution against normalized Haar. The order around each oriented plaquette is unchanged. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {n : ℕ} [NeZero n]

open ActualU1GaugeAdmissionU01

theorem rotated_face (g : Frames n) (U : Config n) (x : Site n) (i j : Fin 4) :
    plaquetteGroup (gauge g U) x i j = g x * plaquetteGroup U x i j * (g x)⁻¹ := by
  have e : advance (advance x i) j = advance (advance x j) i :=
    DFunLike.congr_fun (advancePerm_comm i j) x
  simp only [plaquetteGroup,gauge,e]
  group

theorem rotated_trace (g u : SU2) :
    traceReal (fundamental (g * u * g⁻¹)) = traceReal (fundamental u) := by
  rw [traceReal,fund_mul,Matrix.trace_mul_comm,← fund_mul,inv_mul_cancel_left]
  rfl

theorem rotated_bump (g u : SU2) :
    cutoffBump (fundamental (g * u * g⁻¹)) = cutoffBump (fundamental u) := by
  simp only [cutoffBump,rotated_trace]

theorem rotated_collar (g u : SU2) :
    collar (fundamental (g * u * g⁻¹)) = collar (fundamental u) := by
  let f := fun v : SU2 => cutoffBump (fundamental v) *
    cutoffBump (star (fundamental (g * u * g⁻¹)) * fundamental v)
  have emb := ((MeasurableEquiv.mulLeft g).trans (MeasurableEquiv.mulRight g⁻¹)).measurableEmbedding
  change (∫ v, f v ∂gaugeHaar) = _
  rw [← (two_sided g g⁻¹).integral_comp emb f,collar]
  apply integral_congr_ae
  filter_upwards with v
  have e : (g * u * g⁻¹)⁻¹ * (g * v * g⁻¹) = g * (u⁻¹ * v) * g⁻¹ := by group
  dsimp only [f]
  rw [← fund_inv,← fund_mul,e,rotated_bump,rotated_bump,fund_mul,fund_inv]

theorem invariant_density (β : ℝ) (g : Frames n) (U : Config n) :
    gaugeDensity β (gauge g U) = gaugeDensity β U := by
  unfold gaugeDensity
  simp only [← plaquette_group_matrix,rotated_face,plaquetteWeight,rotated_collar,rotated_trace]

#print axioms XuGap.SeaRoots.rotated_face
#print axioms XuGap.SeaRoots.rotated_trace
#print axioms XuGap.SeaRoots.rotated_bump
#print axioms XuGap.SeaRoots.rotated_collar
#print axioms XuGap.SeaRoots.invariant_density

end XuGap.SeaRoots
