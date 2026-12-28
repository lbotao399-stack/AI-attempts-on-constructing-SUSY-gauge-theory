import XuGap.ActualD01SpectralProjection
import XuGap.ActualU1FiniteWellDefined
namespace XuGap.ActualD01CollarEnergyExtension
noncomputable section
open scoped Matrix ComplexOrder BigOperators
open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1PolaritySpectralU01
open ActualD01NativeInverse ActualD01SpectralProjection
open ActualU1AdmittedPolarityU01
variable {n:ℕ} [NeZero n]
/-- Proof-only continuous extension of the literal D on the actual admitted support. -/
def overlapExtension (U:Config n):Op n:=
  (1/2:ℂ) • (1+chir*polarityExtension (wilsonH U))
theorem overlap_extension_continuous : Continuous (overlapExtension (n:=n)) := by
  unfold overlapExtension
  exact continuous_const.smul (continuous_const.add
    (continuous_const.mul (polarityExtension_continuous.comp wilsonH_continuous)))
theorem overlap_extension_eq_support (β:ℝ) (U:Config n)
    (ha:gaugeDensity β U≠0):overlapExtension U=overlap U := by
  unfold overlapExtension overlap
  rw [polarityExtension_eq_actual β U (actual_slack_admitted β U ha)]
def energyExtension (U:Config n):Op n:=star (overlapExtension U)*overlapExtension U
theorem energy_extension_continuous : Continuous (energyExtension (n:=n)) := by
  unfold energyExtension
  exact overlap_extension_continuous.matrix_conjTranspose.mul overlap_extension_continuous
theorem energy_extension_psd (U:Config n):(energyExtension U).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self (overlapExtension U)
theorem energy_extension_eq_support (β:ℝ) (U:Config n)
    (ha:gaugeDensity β U≠0):energyExtension U=inverseEnergy U := by
  unfold energyExtension inverseEnergy
  rw [overlap_extension_eq_support β U ha]
/-- A spectral mask as a function of the PSD matrix alone. No measurable-frame hypothesis. -/
def psdMask (A:Op n) (h:A.PosSemidef) (keep:ℝ → Bool):Op n :=
  spec h.1.eigenvectorUnitary.val (fun i=>if keep (h.1.eigenvalues i) then 1 else 0)
theorem original_mask_psd (U:Config n) (keep:ℝ → Bool):
    energyMask U keep=psdMask (inverseEnergy U) (energy_positive U) keep:=rfl
omit [NeZero n] in
theorem psdMask_congr {A B:Op n} (he:A=B) (hA:A.PosSemidef) (hB:B.PosSemidef) (keep:ℝ → Bool):
    psdMask A hA keep=psdMask B hB keep := by subst B; rfl
def extensionMask (U:Config n) (keep:ℝ → Bool):Op n:=
  psdMask (energyExtension U) (energy_extension_psd U) keep
theorem extension_mask_eq_support (β:ℝ) (U:Config n) (ha:gaugeDensity β U≠0)
    (keep:ℝ → Bool):extensionMask U keep=energyMask U keep := by
  rw [extensionMask,original_mask_psd]
  have he:=energy_extension_eq_support β U ha
  exact psdMask_congr he _ _ _
#print axioms overlap_extension_continuous
#print axioms overlap_extension_eq_support
#print axioms energy_extension_continuous
#print axioms energy_extension_psd
#print axioms energy_extension_eq_support
#print axioms original_mask_psd
#print axioms psdMask_congr
#print axioms extension_mask_eq_support
end
end XuGap.ActualD01CollarEnergyExtension
