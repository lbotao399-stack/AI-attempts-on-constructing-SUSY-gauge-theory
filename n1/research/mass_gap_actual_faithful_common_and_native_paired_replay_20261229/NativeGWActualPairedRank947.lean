import XuGap.NativeGWActualAntiunitary947
import XuGap.NativeGWActualPairedExist947
import XuGap.NativeGWPairedBasisRank947
namespace XuGap.NativeGWActualPairedKernel947
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 2000000
open scoped InnerProductSpace Matrix
open XuGap.NativeGWActualAntiunitary947 XuGap.NativeGWPairedBasisRank947
open XuGap.NativeGWMatrixProjection947 XuGap.ActualU2QuaternionicBasis
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualNativeOccupiedComparison
theorem actual_rank4_paired_kernel (n:ℕ) [NeZero n]
    (F:Matrix (FullIndex n) (FullIndex n) ℂ) (hF:jReal (jMatrix n) F)
    (hRank:Module.finrank ℂ (kernel n F)=4):
    ∃ L:List (Euc (FullIndex n)×Euc (FullIndex n)),
      GoodPairs (@nativeJ n _) (kernel n F) L ∧ L.length=2:=by
  letI : InnerProductSpace ℂ (Euc (FullIndex n)) := PiLp.innerProductSpace (fun _ : FullIndex n => ℂ)
  obtain ⟨L,hL⟩:=native_paired_kernel_exists n F hF
  have h:=goodPairs_finrank (@nativeJ n _) (kernel n F) L hL
  rw [hRank] at h
  exact ⟨L,hL,by omega⟩

end
end XuGap.NativeGWActualPairedKernel947
#print axioms XuGap.NativeGWActualPairedKernel947.actual_rank4_paired_kernel
