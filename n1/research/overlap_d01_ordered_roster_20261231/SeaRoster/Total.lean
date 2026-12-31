import SeaRoster.Envelope

/-! Cauchy uses the complete atomic spectral measure of the same frame. -/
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
def unrestricted (U : r.gaugeConfig) (t : ℝ) :=
  ∑ c ∈ spectrumRows U, coat I F U t c

theorem unrestricted_nn (t : ℝ) : 0 ≤ unrestricted r I F U t :=
  Finset.sum_nonneg fun _ _ => coat_nn _ _ _ _ _

theorem frame_cauchy :
    unrestricted r I F U t ^ 2 ≤
      (∑ c ∈ spectrumRows U, fan I F U t c ^ 2) * massSq r I F := by
  have e (c : ℝ) : coat I F U t c = fan I F U t c * Real.sqrt (area I F U c) := by
    change (1 + SeaLocal.weight t c) * area I F U c =
      (SeaLocal.weight t c + 1) * Real.sqrt (area I F U c) * Real.sqrt (area I F U c)
    rw [add_comm,mul_assoc,Real.mul_self_sqrt (area_nn _ _ _ _)]
  have s : (∑ c ∈ spectrumRows U, Real.sqrt (area I F U c)^2) = massSq r I F := by
    simp_rw [Real.sq_sqrt (area_nn I F U _)]
    exact area_total I F U
  unfold unrestricted
  simp_rw [e]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq (by rw [s])

include ht hu cap in
theorem two_price :
    density r t U * unrestricted r I F U t ^ 2 ≤ 2 * D * power r U I F t := by
  have m := massSq_nn r I F
  apply le_trans (mul_le_mul_of_nonneg_left (frame_cauchy r U I F) (density_nn r U ht hu))
  rw [← mul_assoc,mul_right_comm 2]
  exact mul_le_mul (fan_power r U ht hu I F) cap m
    (mul_nonneg (by norm_num) (power_nn r U ht hu I F))

#print axioms XuGap.SeaRoster.unrestricted
#print axioms XuGap.SeaRoster.unrestricted_nn
#print axioms XuGap.SeaRoster.frame_cauchy
#print axioms XuGap.SeaRoster.two_price

end XuGap.SeaRoster
