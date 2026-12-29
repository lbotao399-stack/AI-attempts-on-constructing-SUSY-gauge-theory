import XuGap.ActualStationaryCoverTransportDefect948
import NativeSign

/-! The original transported sign involution defect, grouped on
the true combined integer displacement BEFORE periodization.
The same original QColor and native CONCAT source give the
8δ M₂ M₀ cover row budget. -/
noncomputable section
namespace XuGap.ActualStationaryUnperiodizedDefect948
open scoped BigOperators
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualNativePhysicalSignPath XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativeBandSignHaar XuGap.ActualNativePhysicalSignWeightedDefect XuGap.ActualNativePhysicalSignSize
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift
open XuGap.ActualMagneticSignedPaths
open XuGap.ActualStationaryCoverGenericGroup948
open XuGap.ActualStationaryCoverGenericDefect948 XuGap.ActualStationaryCoverTransportDefect948
variable {n:ℕ} [NeZero n]

def coverWeight (r:Index):ℝ:=Real.exp (nativeRate*indexLength r)
def coverTerm (k:ℕ) (A:Config n) (x:Site n) (p:Index×Index):COp:=
  transportTerm (torusShift n) (QColor k) (physicalOrderTransport n (nativeU A)) x p
def coverDefect (k:ℕ) (A:Config n) (x:Site n) (d:Index):COp:=
  grouped (coverTerm k A x) d

theorem coverWeight_ge (r:Index):1≤coverWeight r:=by
  unfold coverWeight
  apply Real.one_le_exp
  exact mul_nonneg nativeRate_nonneg (Finset.sum_nonneg (fun _ _=>abs_nonneg _))

theorem coverWeight_mul (r s:Index):coverWeight (r+s)≤coverWeight r*coverWeight s:=by
  unfold coverWeight
  rw [←Real.exp_add,←mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (indexLength_add_le r s) nativeRate_nonneg)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem actual_cover_defect_row (k:ℕ) (A:Config n) (δ:ℝ) (hδ:0≤δ) (h:loops A δ) (x:Site n):
    Summable (fun d=>coverWeight d*‖coverDefect k A x d‖) ∧
      (∑' d,coverWeight d*‖coverDefect k A x d‖)≤8*δ*nativeMoment 2*nativeMoment 0:=by
  exact transport_defect_bound (L:=Index) (A:=COp) coverWeight indexLength coverWeight_ge coverWeight_mul
    (torusShift n) (QColor k) (physicalOrderTransport n (nativeU A))
    δ (nativeMoment 0) (nativeMoment 2) hδ (nativeMoment_nonneg 0)
    (QColor_m0_summable k) (QColor_m2_summable k) (QColor_m0_bound k) (QColor_m2_bound k)
    (native_concat hδ h) x

end XuGap.ActualStationaryUnperiodizedDefect948
end
#print axioms XuGap.ActualStationaryUnperiodizedDefect948.actual_cover_defect_row
