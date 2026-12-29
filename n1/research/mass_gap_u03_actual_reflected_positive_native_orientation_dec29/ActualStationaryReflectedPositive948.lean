import XuGap.ActualStationaryReflectedPullSeries948
import XuGap.ActualStationaryNativeSignDefect948

/-! Same native signSource in the literal reflected SpinRead chart,
with sign reversed to physical ORIGINAL convention. Exact spectral
positive physical projection equals pulled negative native
projection at every actual admissible curved field. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedPositive948
open scoped Matrix BigOperators
open Matrix
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op Config)
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativeSpectralProjection XuGap.ActualMagneticWeightedSign XuGap.ActualMagneticSignMatrix
open XuGap.ActualStationaryNativeProjectorSource948
open XuGap.ActualStationaryReflectedPullSeries948
variable {n:ℕ} [NeZero n]

def physicalRaw (k:ℕ) (A:Config n):Op n:= -pullMatrix (signSource k A)

theorem physicalRaw_hermitian (k:ℕ) (A:Config n):(physicalRaw k A).IsHermitian:=by
  change (-pullMatrix (signSource k A))ᴴ = -pullMatrix (signSource k A)
  rw [Matrix.conjTranspose_neg,←pull_star,show (signSource k A)ᴴ=signSource k A from sign_hermitian k A]

theorem physicalRaw_defect (k:ℕ) (A:Config n):
    physicalRaw k A*physicalRaw k A-1=pullMatrix (signSource k A*signSource k A-1):=by
  unfold physicalRaw
  rw [neg_mul_neg,←pull_mul,pull_sub',pull_one']

theorem physical_positive_eq_sampled (k:ℕ) (A:Config n) (δ:ℝ) (hδ:0≤δ)
    (h:loops A δ) (hq:loss δ<1):
    positiveProjection (physicalRaw k A) (physicalRaw_hermitian k A)=sampledH k A:=by
  let B:=signSource k A
  let W:=physicalRaw k A
  have hr(i:Slot n):∑ j,‖(W*W-1) i j‖≤loss δ:=by
    change ∑ j,‖(physicalRaw k A*physicalRaw k A-1) i j‖≤_
    rw [physicalRaw_defect,pull_unweighted_row]
    exact source_defect hδ h k (nativeSlot n i)
  have he:=weighted_sign_eq_spectral W (physicalRaw_hermitian k A) (loss δ) (loss_nonneg hδ) hq hr
  unfold positiveProjection
  rw [show spectralSign W (physicalRaw_hermitian k A)=W*(1+weightedSignTail (W*W-1)) from he.symm]
  change (1/2:ℂ)•(1+(-pullMatrix B)*(1+weightedSignTail (physicalRaw k A*physicalRaw k A-1)))=_
  rw [physicalRaw_defect,←pull_weightedSignTail]
  -- Both sides are now the original negative native formula under pullMatrix.
  unfold sampledH
  rw [native_occupied_exact_series k A δ hδ h hq]
  simp only [pull_sub',pull_smul',pull_add,pull_mul,pull_one']
  change (1/2:ℂ)•(1+(-pullMatrix B)*(1+pullMatrix (weightedSignTail (B*B-1))))=
    1-(1/2:ℂ)•(1+pullMatrix B*(1+pullMatrix (weightedSignTail (B*B-1))))
  rw [neg_mul]
  module

end XuGap.ActualStationaryReflectedPositive948
end
#print axioms XuGap.ActualStationaryReflectedPositive948.physicalRaw_hermitian
#print axioms XuGap.ActualStationaryReflectedPositive948.physicalRaw_defect
#print axioms XuGap.ActualStationaryReflectedPositive948.physical_positive_eq_sampled
