import SeaRoster.Centered
import SeaRoster.Total

/-! The centered Cauchy bound consumes the measured one-row energy, without a second moment of that energy. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoster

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
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
variable {d : ℕ} (r : FixedRegulator) (U : r.gaugeConfig)
variable {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable {t b D : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hb : 0 < b)
variable (cap : massSq r I F ≤ D)
def action (U : r.gaugeConfig) (t : ℝ) :=
  ∑ c ∈ spectrumRows U, weightAt I F U t c

theorem action_nn (t : ℝ) : 0 ≤ action r I F U t :=
  Finset.sum_nonneg fun _ _ => weightAt_nn _ _ _ _ _

include ht hu in
theorem square_identity :
    density r t U * ∑ c ∈ spectrumRows U, SeaLocal.weight t c ^ 2 * area I F U c =
      SeaIsotropy.aggregate r I F t U := by
  by_cases g : gaugeDensity r.beta U = 0
  · simp [density,g,SeaIsotropy.aggregate,energy]
  have ax : Active r.beta U t := ⟨g,ht,hu⟩
  simp only [area,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← slices_energy r ht hu _ U]
  apply Finset.sum_congr rfl
  intro c hc
  rw [← mul_pow,weight_component ax _ hc]

include ht hu cap in
theorem centered_square :
    density r t U * action r I F U t ^ 2 ≤ D * SeaIsotropy.aggregate r I F t U := by
  let z (c : ℝ) := Real.sqrt (area I F U c)
  have z2 (c : ℝ) : z c ^ 2 = area I F U c := Real.sq_sqrt (area_nn _ _ _ _)
  have hw (c : ℝ) : z c * (SeaLocal.weight t c * z c) = weightAt I F U t c := by
    rw [mul_left_comm,← sq,z2]
    rfl
  have h := Finset.sum_mul_sq_le_sq_mul_sq (spectrumRows U) z (fun c => SeaLocal.weight t c*z c)
  simp_rw [hw,mul_pow,z2,area_total] at h
  apply le_trans (mul_le_mul_of_nonneg_left h (density_nn r U ht hu))
  rw [mul_left_comm,square_identity r U I F ht hu]
  exact mul_le_mul_of_nonneg_right cap
    (Finset.sum_nonneg fun i _ => mul_nonneg (density_nn r _ ht hu) (sq_nonneg _))

#print axioms XuGap.SeaRoster.action
#print axioms XuGap.SeaRoster.action_nn
#print axioms XuGap.SeaRoster.square_identity
#print axioms XuGap.SeaRoster.centered_square

end XuGap.SeaRoster
