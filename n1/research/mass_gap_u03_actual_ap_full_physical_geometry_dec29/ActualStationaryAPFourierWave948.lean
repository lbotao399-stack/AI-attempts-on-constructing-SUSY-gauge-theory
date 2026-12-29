import XuGap.ActualStationaryAPOriginalSite948

/-! Actual Bloch wave on the selected spin torus. The shifted
Fourier momentum character carries precisely the AP seam sign
already present in the literal transported lifted path. No
periodic/AP spectral identification is made. -/
noncomputable section
namespace XuGap.ActualStationaryAPFourierWave948
open scoped BigOperators
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryAPSpinCocycle948 XuGap.ActualStationaryAPOriginalSite948
open XuGap.ActualStationaryReflectedEndpoint948
variable {n:ℕ} [NeZero n]

def wave (q:Fin 4→ℂ) (x:Site n):ℂ:=∏ i,q i^((x i).val:ℤ)
def displacementWave (q:Fin 4→ℂ) (r:Index):ℂ:=∏ i,q i^(r i)

omit [NeZero n] in
theorem axis_phase_prod (ap:Fin 4→Bool) (x:Site n) (r:Index):
    apSign ap x r=∏ i:Fin 4,(-1:ℂ)^(if ap i then wind x r i else 0):=by
  unfold apSign windingSum
  induction (Finset.univ:Finset (Fin 4)) using Finset.induction_on with
  | empty=>simp
  | @insert i S hi ih=>rw [Finset.sum_insert hi,Finset.prod_insert hi,zpow_add₀ (by norm_num:(-1:ℂ)≠0),ih]

theorem ap_wave_transport (ap:Fin 4→Bool) (q:Fin 4→ℂ) (h0:∀ i,q i≠0)
    (hN:∀ i,q i^(n:ℤ)=if ap i then -1 else 1) (x:Site n) (r:Index):
    apSign ap x r*wave q (torusShift n x r)=wave q x*displacementWave q r:=by
  rw [axis_phase_prod]
  unfold wave displacementWave
  rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hP:(-1:ℂ)^(if ap i then wind x r i else 0)=q i^((n:ℤ)*wind x r i):=by
    rw [_root_.zpow_mul,hN]
    by_cases h:ap i=true <;> simp [h]
  rw [hP,←zpow_add₀ (h0 i),←zpow_add₀ (h0 i),wind_num]
  congr 1
  ring

theorem physical_ap_wave_transport (ap:Fin 4→Bool) (q:Fin 4→ℂ)
    (h0:∀ i,q i≠0) (hN:∀ i,q i^(n:ℤ)=if ap i then -1 else 1)
    (x:XuGap.ActualFiniteSU2OverlapU01.Site n) (r:Index):
    originalAPSign ap x r*wave q (originalSite (physicalEndpoint x r))=
      wave q (originalSite x)*displacementWave q r:=by
  rw [original_site_endpoint]
  exact ap_wave_transport ap q h0 hN (originalSite x) r

end XuGap.ActualStationaryAPFourierWave948
end
#print axioms XuGap.ActualStationaryAPFourierWave948.axis_phase_prod
#print axioms XuGap.ActualStationaryAPFourierWave948.ap_wave_transport
#print axioms XuGap.ActualStationaryAPFourierWave948.physical_ap_wave_transport
