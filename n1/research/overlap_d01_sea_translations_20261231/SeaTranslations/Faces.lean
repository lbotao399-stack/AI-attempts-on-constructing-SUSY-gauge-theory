import SeaTranslations.MirrorLinks

/-! The face weight can be reversed or moved to another corner, including the convolution in the original cutoff. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {n : ℕ} [NeZero n]
open ActualMicroscopicRowsU01 ActualU1GaugeAdmissionU01

theorem collar_reverse (u : SU2) :
    collar (fundamental u⁻¹) = collar (fundamental u) := by
  let f := fun v : SU2 => cutoffBump (fundamental v) *
    cutoffBump (star (fundamental u⁻¹) * fundamental v)
  change (∫ v, f v ∂gaugeHaar) = _
  rw [← (measurePreserving_mul_left gaugeHaar u⁻¹).integral_comp
    (MeasurableEquiv.mulLeft u⁻¹).measurableEmbedding f,collar]
  apply integral_congr_ae
  filter_upwards with v
  simp only [f,← fund_inv,← fund_mul,inv_inv,mul_inv_cancel_left]
  rw [mul_comm]

theorem weight_reverse (β : ℝ) (u : SU2) :
    plaquetteWeight β (fundamental u⁻¹) = plaquetteWeight β (fundamental u) := by
  unfold plaquetteWeight
  rw [collar_reverse,fund_inv,traceReal,Matrix.star_eq_conjTranspose,Matrix.trace_conjTranspose]
  rfl

def face (β : ℝ) (U : Config n) (x : Site n) (i j : Fin 4) : ℝ :=
  plaquetteWeight β (plaquette U x i j)

theorem face_swap (β : ℝ) (U : Config n) (x : Site n) (i j : Fin 4) :
    face β U x i j = face β U x j i := by
  have h : plaquetteGroup U x i j = (plaquetteGroup U x j i)⁻¹ := by
    unfold plaquetteGroup
    group
  rw [face,face,← plaquette_group_matrix,← plaquette_group_matrix,h,weight_reverse]

#print axioms XuGap.SeaTranslations.collar_reverse
#print axioms XuGap.SeaTranslations.weight_reverse
#print axioms XuGap.SeaTranslations.face
#print axioms XuGap.SeaTranslations.face_swap

end XuGap.SeaTranslations
