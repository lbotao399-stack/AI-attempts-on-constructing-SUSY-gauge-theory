import XuGap.ActualStationaryAPPhysicalProjection948
import NativeReality

/-! Original AP spin phases are real. The same actual native
quaternionic conjugation therefore applies to the actual AP sign
and its negative occupied projector, without equating the AP
projector to the periodic magnetic projector. -/
noncomputable section
namespace XuGap.ActualStationaryAPReality948
open scoped Matrix BigOperators
open Matrix
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config Slot Op)
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativePhysicalSignJ XuGap.ActualNativeSpectralProjection
open XuGap.ActualNativeSpectralReality XuGap.ActualNativeQuaternionicMatrix
open XuGap.ActualNativeQuaternionicGraph
open XuGap.ActualStationaryAPNativePath948 XuGap.ActualStationaryAPNativeDefect948
open XuGap.ActualStationaryAPPhysicalProjection948
variable {n:ℕ} [NeZero n]

theorem ap_raw_native_real (ap:Fin 4→Bool) (k:ℕ) (A:Config n):
    nativeReal (apSignSource ap k A):=
  actualSignMatrix_J n k (apU ap (nativeU A)) (apU_real ap _ (nativeU_real A)) (apU_norm ap _ (native_norm A))

theorem ap_spectral_real (ap:Fin 4→Bool) (k:ℕ) (A:Config n) (δ:ℝ)
    (hδ:0≤δ) (h:loops A δ) (hq:loss δ<1):
    nativeReal (spectralSign (apSignSource ap k A) (ap_hermitian ap k A)):=
  spectral_sign_reality _ _ (ap_hermitian ap k A) (ap_raw_native_real ap k A)
    _ (loss_nonneg hδ) hq (ap_native_unweighted_row ap k A δ hδ h)

theorem ap_occupied_real (ap:Fin 4→Bool) (k:ℕ) (A:Config n) (δ:ℝ)
    (hδ:0≤δ) (h:loops A δ) (hq:loss δ<1):
    nativeReal (apOccupiedNative ap k A):=
  jReal_sub (jMatrix n) _ _ (jReal_one (jMatrix n))
    (positiveProjection_jReal (jMatrix n) _ (ap_hermitian ap k A) (ap_spectral_real ap k A δ hδ h hq))

theorem ap_occupied_idem (ap:Fin 4→Bool) (k:ℕ) (A:Config n) (δ:ℝ)
    (hδ:0≤δ) (h:loops A δ) (hq:loss δ<1):
    apOccupiedNative ap k A*apOccupiedNative ap k A=apOccupiedNative ap k A:=by
  have he:=positiveProjection_idem _ (ap_hermitian ap k A) (loss δ) hq (ap_native_unweighted_row ap k A δ hδ h)
  unfold apOccupiedNative
  rw [sub_mul,one_mul,mul_sub,mul_one,he,sub_self,sub_zero]

theorem ap_occupied_hermitian (ap:Fin 4→Bool) (k:ℕ) (A:Config n):
    (apOccupiedNative ap k A).IsHermitian:=by
  change (apOccupiedNative ap k A)ᴴ=apOccupiedNative ap k A
  have e : (positiveProjection _ (ap_hermitian ap k A))ᴴ = positiveProjection _ (ap_hermitian ap k A) :=
    positiveProjection_star _ _
  rw [apOccupiedNative,conjTranspose_sub,conjTranspose_one,e]

end XuGap.ActualStationaryAPReality948
end
#print axioms XuGap.ActualStationaryAPReality948.ap_raw_native_real
#print axioms XuGap.ActualStationaryAPReality948.ap_spectral_real
#print axioms XuGap.ActualStationaryAPReality948.ap_occupied_real
#print axioms XuGap.ActualStationaryAPReality948.ap_occupied_idem
#print axioms XuGap.ActualStationaryAPReality948.ap_occupied_hermitian
