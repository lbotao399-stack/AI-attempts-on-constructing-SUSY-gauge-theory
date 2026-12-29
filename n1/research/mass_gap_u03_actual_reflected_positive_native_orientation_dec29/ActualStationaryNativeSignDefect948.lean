import XuGap.ActualStationaryNativeProjectorSource948
import XuGap.ActualStationaryWeightedGramProduct948

/-! Export the original native full weighted defect for exactly the
same signSource k A (not only its unweighted row). Actual concat
and flatten of the literal path kernel pay fixed color-spin factor12. -/
noncomputable section
namespace XuGap.ActualStationaryNativeSignDefect948
open scoped Matrix BigOperators
open Matrix
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignSize
open XuGap.ActualNativePhysicalSignPath XuGap.ActualNativePhysicalSignWeightedDefect
open XuGap.ActualNativePhysicalSignDefect XuGap.ActualNativeBandSignHaar XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativeQColor XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualStationaryWeightedGramProduct948
variable {n:ℕ} [NeZero n]

theorem native_weighted_defect (k:ℕ) (A:Config n) (δ:ℝ) (hδ:0≤δ) (h:loops A δ):
    bound (fullWeight n) (signSource k A*signSource k A-1) (loss δ) := by
  let B:=physicalSignKernel n k (nativeU A)
  let D (x y:ActualNativeTorusWeight.Site n):COp:=(∑ z, B x z*B z y)-(if x=y then 1 else 0)
  have hE:flatten D=signSource k A*signSource k A-1:=by
    unfold D B signSource actualSignMatrix
    rw [flatten_sub,flatten_mul,flatten_one]
  have hh:=physicalSignKernel_defect_fromConcat n k (nativeU A) δ hδ (native_norm A) (native_concat hδ h)
  have hR:=flatten_row D _ hh.1
  have hC:=flatten_col D _ hh.2
  have hEq:12*(8*δ*nativeMoment 2*nativeMoment 0)=loss δ:=by unfold loss; ring
  rw [hE,hEq] at hR hC
  exact ⟨hR,hC⟩

theorem native_weighted_source (k:ℕ) (A:Config n):
    bound (fullWeight n) (signSource k A) (12*nativeMoment 0) := by
  let B:=physicalSignKernel n k (nativeU A)
  exact ⟨flatten_row B _ (physicalSignKernel_row n k (nativeU A) (native_norm A)),
    flatten_col B _ (physicalSignKernel_col n k (nativeU A) (native_norm A) (native_star A))⟩

end XuGap.ActualStationaryNativeSignDefect948
end
#print axioms XuGap.ActualStationaryNativeSignDefect948.native_weighted_defect
#print axioms XuGap.ActualStationaryNativeSignDefect948.native_weighted_source
