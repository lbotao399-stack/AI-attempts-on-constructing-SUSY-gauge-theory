import XuGap.NativeGWActualAntiunitary947
import XuGap.ActualU2QuaternionicBasis
namespace XuGap.NativeGWActualPairedKernel947
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 2000000
open scoped InnerProductSpace Matrix
open XuGap.NativeGWActualAntiunitary947
open XuGap.NativeGWMatrixProjection947 XuGap.ActualU2QuaternionicBasis
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualNativeOccupiedComparison
abbrev kernel (n:ℕ) [NeZero n] (F:Matrix (FullIndex n) (FullIndex n) ℂ):Submodule ℂ (Euc (FullIndex n)):=
  LinearMap.ker (Matrix.toEuclideanLin (occupiedHalfOverlap n F))

/-- Literal paired basis on the actual native occupied kernel.
The original orientation uses negative antiunitary partners. -/
theorem native_paired_kernel_exists (n:ℕ) [NeZero n]
    (F:Matrix (FullIndex n) (FullIndex n) ℂ) (hF:jReal (jMatrix n) F):
    ∃ L:List (Euc (FullIndex n)×Euc (FullIndex n)),
      GoodPairs (@nativeJ n _) (kernel n F) L:=by
  letI : InnerProductSpace ℂ (Euc (FullIndex n)) := PiLp.innerProductSpace (fun _ : FullIndex n => ℂ)
  have hneg (u:Euc (FullIndex n)) : nativeJ (-u) = -nativeJ u := by
    simpa using nativeJ_smul (-1) u
  exact quaternionic_basis_exists (@nativeJ n _) nativeJ_twice hneg nativeJ_inner
    (kernel n F) (fun u hu => nativeJ_kernel F hF u hu)


end
end XuGap.NativeGWActualPairedKernel947
#print axioms XuGap.NativeGWActualPairedKernel947.native_paired_kernel_exists
