import XuGap.ActualStationaryAPPhysicalKernel948
import XuGap.ActualStationaryAPCutMatrix948

/-! Physical positive projection of actual AP kernel equals reflected
native negative AP projector with endpoint cut. AP and periodic
occupied spaces are NOT identified. -/
noncomputable section
namespace XuGap.ActualStationaryAPPhysicalProjection948
open scoped Matrix BigOperators
open Matrix
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op Config)
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualNativeSpectralProjection XuGap.ActualMagneticWeightedSign XuGap.ActualMagneticSignMatrix
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryReflectedPullSeries948
open XuGap.ActualStationaryAPOriginalSite948 XuGap.ActualStationaryAPNativeDefect948
open XuGap.ActualStationaryAPPhysicalKernel948 XuGap.ActualStationaryAPCutMatrix948
variable {n:ℕ} [NeZero n]

theorem ap_raw_cut (ap:Fin 4→Bool) (k:ℕ) (A:Config n):
    apPhysicalRaw ap k A=cutMatrix ap (-pullMatrix (apSignSource ap k A)):=by
  ext i j
  simp [apPhysicalRaw,cutMatrix,original_cut_real]

theorem ap_raw_hermitian (ap:Fin 4→Bool) (k:ℕ) (A:Config n):
    (apPhysicalRaw ap k A).IsHermitian:=by
  rw [ap_raw_cut]
  change (cutMatrix ap (-pullMatrix (apSignSource ap k A)))ᴴ=_
  rw [←cut_star,Matrix.conjTranspose_neg,←pull_star,show (apSignSource ap k A)ᴴ=apSignSource ap k A from ap_hermitian ap k A]

theorem ap_raw_defect (ap:Fin 4→Bool) (k:ℕ) (A:Config n):
    apPhysicalRaw ap k A*apPhysicalRaw ap k A-1=
      cutMatrix ap (pullMatrix (apSignSource ap k A*apSignSource ap k A-1)):=by
  rw [ap_raw_cut,←cut_mul,neg_mul_neg,←pull_mul]
  rw [show (1:Op n)=cutMatrix ap (pullMatrix (1:Matrix (FullIndex n) (FullIndex n) ℂ)) by rw [pull_one',cut_one]]
  rw [←cut_sub,←pull_sub']
 
theorem ap_native_unweighted_row (ap:Fin 4→Bool) (k:ℕ) (A:Config n) (δ:ℝ)
    (hδ:0≤δ) (h:loops A δ) (i:FullIndex n):
    ∑ j,‖(apSignSource ap k A*apSignSource ap k A-1) i j‖≤loss δ:=by
  refine (Finset.sum_le_sum fun j _ => le_mul_of_one_le_left (norm_nonneg _)
    (show 1 ≤ fullWeight n i j from torusWeight_ge n nativeRate nativeRate_nonneg i.1 j.1)).trans ?_
  exact (ap_weighted_defect ap k A δ hδ h).1 i

theorem ap_raw_unweighted_row (ap:Fin 4→Bool) (k:ℕ) (A:Config n) (δ:ℝ)
    (hδ:0≤δ) (h:loops A δ) (i:Slot n):
    ∑ j,‖(apPhysicalRaw ap k A*apPhysicalRaw ap k A-1) i j‖≤loss δ:=by
  rw [ap_raw_defect]
  simp_rw [cut_norm]
  rw [pull_unweighted_row]
  exact ap_native_unweighted_row ap k A δ hδ h (nativeSlot n i)

def apOccupiedNative (ap:Fin 4→Bool) (k:ℕ) (A:Config n):Matrix (FullIndex n) (FullIndex n) ℂ:=
  1-positiveProjection (apSignSource ap k A) (ap_hermitian ap k A)

theorem ap_occupied_series (ap:Fin 4→Bool) (k:ℕ) (A:Config n) (δ:ℝ)
    (hδ:0≤δ) (h:loops A δ) (hq:loss δ<1):
    apOccupiedNative ap k A=
      1-(1/2:ℂ) • (1+apSignSource ap k A*(1+weightedSignTail (apSignSource ap k A*apSignSource ap k A-1))) := by
  unfold apOccupiedNative positiveProjection
  have hh:=weighted_sign_eq_spectral (apSignSource ap k A) (ap_hermitian ap k A) (loss δ)
    (loss_nonneg hδ) hq (ap_native_unweighted_row ap k A δ hδ h)
  rw [show spectralSign (apSignSource ap k A) (ap_hermitian ap k A)=
    apSignSource ap k A*(1+weightedSignTail (apSignSource ap k A*apSignSource ap k A-1)) from hh.symm]

theorem ap_positive_eq_reflected_native (ap:Fin 4→Bool) (k:ℕ) (A:Config n) (δ:ℝ)
    (hδ:0≤δ) (h:loops A δ) (hq:loss δ<1):
    positiveProjection (apPhysicalRaw ap k A) (ap_raw_hermitian ap k A)=
      cutMatrix ap (pullMatrix (apOccupiedNative ap k A)):=by
  unfold positiveProjection
  have hh:=weighted_sign_eq_spectral (apPhysicalRaw ap k A) (ap_raw_hermitian ap k A) (loss δ)
    (loss_nonneg hδ) hq (ap_raw_unweighted_row ap k A δ hδ h)
  rw [show spectralSign (apPhysicalRaw ap k A) (ap_raw_hermitian ap k A)=
    apPhysicalRaw ap k A*(1+weightedSignTail (apPhysicalRaw ap k A*apPhysicalRaw ap k A-1)) from hh.symm]
  rw [ap_raw_defect,←cut_weightedSignTail,←pull_weightedSignTail,ap_raw_cut]
  rw [ap_occupied_series ap k A δ hδ h hq]
  simp only [pull_sub',pull_smul',pull_add,pull_mul,pull_one',cut_sub,cut_smul,cut_add,cut_mul,cut_one,cut_neg]
  rw [neg_mul]
  module

end XuGap.ActualStationaryAPPhysicalProjection948
end
#print axioms XuGap.ActualStationaryAPPhysicalProjection948.ap_raw_cut
#print axioms XuGap.ActualStationaryAPPhysicalProjection948.ap_raw_hermitian
#print axioms XuGap.ActualStationaryAPPhysicalProjection948.ap_raw_defect
#print axioms XuGap.ActualStationaryAPPhysicalProjection948.ap_native_unweighted_row
#print axioms XuGap.ActualStationaryAPPhysicalProjection948.ap_raw_unweighted_row
#print axioms XuGap.ActualStationaryAPPhysicalProjection948.ap_occupied_series
#print axioms XuGap.ActualStationaryAPPhysicalProjection948.ap_positive_eq_reflected_native
