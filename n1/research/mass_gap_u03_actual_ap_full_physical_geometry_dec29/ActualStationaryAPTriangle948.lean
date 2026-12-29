import XuGap.ActualStationaryAPRelativeChart948

/-! Shortest-path AP phase normalization is NOT a global algebra
automorphism. Its triangle curvature is a genuine spin winding and
has the same original exponential reserve. Exact signed ordered
multiplications can therefore be compared only with this error. -/
noncomputable section
namespace XuGap.ActualStationaryAPTriangle948
open scoped BigOperators
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryAPSpinCocycle948 XuGap.ActualStationaryAPOriginalSite948
open XuGap.ActualStationaryAPActualRelative948 XuGap.ActualStationaryAPRelativeChart948
open XuGap.ActualStationaryReflectedEndpoint948 XuGap.ActualStationaryReflectedBandWidth948
local notation "PSite" => XuGap.ActualFiniteSU2OverlapU01.Site
variable {n:ℕ} [NeZero n]

theorem physical_endpoint_add (x:PSite n) (r s:Index):
    physicalEndpoint (physicalEndpoint x r) s=physicalEndpoint x (r+s):=by
  have h:turnA (r+s)=turnA r+turnA s:=by
    funext i
    by_cases hi:i=2 <;> simp [turnA,hi,Pi.add_apply,neg_add,add_comm]
  unfold physicalEndpoint
  rw [Equiv.apply_symm_apply,h,torusShift_add]

theorem original_ap_add (ap:Fin 4→Bool) (x:PSite n) (r s:Index):
    originalAPSign ap x (r+s)=originalAPSign ap x r*originalAPSign ap (physicalEndpoint x r) s:=by
  unfold originalAPSign
  rw [original_site_endpoint,apSign_add]

theorem index_length_add_le (r s:Index):indexNatLength (r+s) ≤ indexNatLength r+indexNatLength s:=by
  unfold indexNatLength
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact Int.natAbs_add_le _ _

def trianglePhase (ap:Fin 4→Bool) (x:PSite n) (r s t:Index):ℂ:=
  originalAPSign ap x r*originalAPSign ap (physicalEndpoint x r) s*(originalAPSign ap x t)⁻¹

theorem trianglePhase_relative (ap:Fin 4→Bool) (x:PSite n) (r s t:Index)
    (he:physicalEndpoint x (r+s)=physicalEndpoint x t):
    trianglePhase ap x r s t=normalizedAP ap x (r+s) t:=by
  rw [relative_chart ap x (r+s) t he,original_ap_add]
  unfold trianglePhase
  ring

theorem triangle_phase_error (ap:Fin 4→Bool) (x:PSite n) (r s t:Index)
    (he:physicalEndpoint x (r+s)=physicalEndpoint x t) (ht:indexNatLength t ≤ indexNatLength (r+s))
    (a b R S:ℝ) (hab:b<a) (hr:(indexNatLength r:ℝ)≤R) (hs:(indexNatLength s:ℝ)≤S)
    (c d:ℂ):
    ‖c*d*(trianglePhase ap x r s t-1)‖*Real.exp (b*(R+S))≤
      2*Real.exp (-(a-b)*(n:ℝ)/2)*(‖c‖*Real.exp (a*R))*(‖d‖*Real.exp (a*S)):=by
  rw [trianglePhase_relative ap x r s t he]
  have hlen:(indexNatLength (r+s):ℝ)≤(indexNatLength r:ℝ)+indexNatLength s:=by exact_mod_cast index_length_add_le r s
  have h:=actual_open_phase_error ap x (r+s) t he ht a b (R+S) hab (hlen.trans (add_le_add hr hs)) (c*d)
  calc
    _≤2*Real.exp (-(a-b)*(n:ℝ)/2)*(‖c*d‖*Real.exp (a*(R+S))):=h
    _=_:=by rw [norm_mul,mul_add,Real.exp_add];ring

end XuGap.ActualStationaryAPTriangle948
end
#print axioms XuGap.ActualStationaryAPTriangle948.physical_endpoint_add
#print axioms XuGap.ActualStationaryAPTriangle948.original_ap_add
#print axioms XuGap.ActualStationaryAPTriangle948.index_length_add_le
#print axioms XuGap.ActualStationaryAPTriangle948.trianglePhase_relative
#print axioms XuGap.ActualStationaryAPTriangle948.triangle_phase_error
