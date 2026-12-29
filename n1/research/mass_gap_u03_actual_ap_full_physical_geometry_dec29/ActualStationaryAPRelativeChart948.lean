import XuGap.ActualStationaryAPActualRelative948
import XuGap.ActualStationaryAPOriginalSite948

/-! Actual shortest-path phase normalized on one open pair. The
same endpoint cut cancels exactly, so the literal physical AP
relative phase is exactly the one of the reflected native path. -/
noncomputable section
namespace XuGap.ActualStationaryAPRelativeChart948
open XuGap.ActualStationaryAPSpinCocycle948
open XuGap.ActualStationaryAPOriginalSite948 XuGap.ActualStationaryAPActualRelative948
open XuGap.ActualStationaryReflectedEndpoint948
open XuGap.ActualNativeHaarWeights
local notation "PSite" => XuGap.ActualFiniteSU2OverlapU01.Site
variable {n:ℕ} [NeZero n]

theorem relative_chart (ap:Fin 4→Bool) (x:PSite n) (r s:Index)
    (he:physicalEndpoint x r=physicalEndpoint x s):
    normalizedAP ap x r s=(originalAPSign ap x s)⁻¹*originalAPSign ap x r:=by
  unfold normalizedAP
  rw [native_original_ap_sign,native_original_ap_sign,he]
  have hi:originalCut ap x≠0:=norm_ne_zero_iff.mp (by rw [original_cut_norm];norm_num)
  have hj:originalCut ap (physicalEndpoint x s)≠0:=norm_ne_zero_iff.mp (by rw [original_cut_norm];norm_num)
  have hs:originalAPSign ap x s≠0:=norm_ne_zero_iff.mp (by unfold originalAPSign; rw [apSign_norm];norm_num)
  rw [original_cut_real]
  field_simp
  ring

end XuGap.ActualStationaryAPRelativeChart948
end
#print axioms XuGap.ActualStationaryAPRelativeChart948.relative_chart
