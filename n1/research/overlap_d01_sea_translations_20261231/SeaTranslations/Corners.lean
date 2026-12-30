import SeaTranslations.Faces

/-! Reindex incident and transverse faces separately. The site permutation depends on whether the reversed axis belongs to the face. -/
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

variable (β : ℝ) (U : Config n) {μ i j : Fin 4}

theorem longitudinal (h : j ≠ μ) (x : Site n) :
    face β (mirrored μ U) x μ j = face β U (flipEnd μ x) μ j := by
  let z := flipEnd μ x
  let g := (U (z,μ))⁻¹
  have e : plaquetteGroup (mirrored μ U) x μ j =
      g * (plaquetteGroup U z μ j)⁻¹ * g⁻¹ := by
    unfold plaquetteGroup
    rw [along_link,cross_link h,along_link,cross_link h,flip_cross h]
    change (U (z,μ))⁻¹ * U (z,j) * ((U (advance z j,μ))⁻¹)⁻¹ *
      (U (reverseSite μ x,j))⁻¹ = _
    rw [← flip_edge μ x]
    change g * U (z,j) * ((U (advance z j,μ))⁻¹)⁻¹ * (U (advance z μ,j))⁻¹ = _
    unfold g
    group
  rw [face,face,← plaquette_group_matrix,← plaquette_group_matrix,e]
  conv_lhs => unfold plaquetteWeight; rw [rotated_trace,rotated_collar]
  exact weight_reverse β (plaquetteGroup U z μ j)

theorem transverse (hi : i ≠ μ) (hj : j ≠ μ) (x : Site n) :
    face β (mirrored μ U) x i j = face β U (reverseSite μ x) i j := by
  simp only [face,plaquette,cross_link hi,cross_link hj,reverse_cross hi,reverse_cross hj]

#print axioms XuGap.SeaTranslations.longitudinal
#print axioms XuGap.SeaTranslations.transverse

end XuGap.SeaTranslations
