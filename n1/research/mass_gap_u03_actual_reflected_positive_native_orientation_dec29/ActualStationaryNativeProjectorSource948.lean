import NativeSign

/-! Exactly the same occupiedNative k used by SampledBand, not a
separate fitted projector. Original flat-sign defect vanishes
entrywise at δ=0 including the actual seam. Native spectral sign
equals the original signed binomial series by existing exact donor. -/
noncomputable section
namespace XuGap.ActualStationaryNativeProjectorSource948
open scoped Matrix BigOperators
open Matrix
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativeSpectralProjection XuGap.ActualMagneticWeightedSign
open XuGap.ActualMagneticSignMatrix
variable {n:ℕ} [NeZero n]

theorem native_flat_defect (k:ℕ) (A:Config n) (h:loops A 0):
    signSource k A*signSource k A=1 := by
  have hs:=source_defect (show (0:ℝ)≤0 by norm_num) h k
  have hRow(i:FullIndex n): ∑ j,‖(signSource k A*signSource k A-1) i j‖≤0:=by
    simpa [loss] using hs i
  have hZ:(signSource k A*signSource k A-1:Matrix (FullIndex n) (FullIndex n) ℂ)=0:=by
    ext i j
    have hj: ‖(signSource k A*signSource k A-1) i j‖≤0:=
      (Finset.single_le_sum (fun j _=>norm_nonneg _) (Finset.mem_univ j)).trans (hRow i)
    exact norm_eq_zero.mp (le_antisymm hj (norm_nonneg _))
  exact sub_eq_zero.mp hZ

theorem native_occupied_exact_series (k:ℕ) (A:Config n) (δ:ℝ) (hδ:0≤δ)
    (h:loops A δ) (hq:loss δ<1):
    occupiedNative k A =
      1-(1/2:ℂ) • (1+signSource k A*(1+weightedSignTail (signSource k A*signSource k A-1))) := by
  have hh:=weighted_sign_eq_spectral (signSource k A) (sign_hermitian k A) (loss δ)
    (loss_nonneg hδ) hq (source_defect hδ h k)
  unfold occupiedNative positiveProjection
  rw [show spectralSign (signSource k A) (sign_hermitian k A)=
    signSource k A*(1+weightedSignTail (signSource k A*signSource k A-1)) from hh.symm]

end XuGap.ActualStationaryNativeProjectorSource948
end
#print axioms XuGap.ActualStationaryNativeProjectorSource948.native_flat_defect
#print axioms XuGap.ActualStationaryNativeProjectorSource948.native_occupied_exact_series
