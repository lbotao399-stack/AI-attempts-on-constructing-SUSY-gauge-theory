import XuGap.ActualStationaryAPReality948
import NativeCharge

/-! Actual AP reflected endpoint cut acts only by real scalar at
each physical site. It therefore commutes with the same original
quaternionic spin conjugation, not a separately chosen partner. -/
noncomputable section
namespace XuGap.ActualStationaryAPPhysicalReality948
open scoped Matrix BigOperators
open Matrix
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config Slot Op)
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativePhysicalSignJ XuGap.ActualNativeSpectralProjection
open XuGap.ActualStationaryAPOriginalSite948 XuGap.ActualStationaryAPCutMatrix948
open XuGap.ActualStationaryAPPhysicalProjection948 XuGap.ActualStationaryAPPhysicalKernel948
open XuGap.ActualStationaryAPReality948
variable {n:ℕ} [NeZero n]

def nativeCutMatrix (ap:Fin 4→Bool) (A:Matrix (FullIndex n) (FullIndex n) ℂ):Matrix (FullIndex n) (FullIndex n) ℂ:=fun i j=>
  originalCut ap ((neutralSite n).symm i.1)*A i j*originalCut ap ((neutralSite n).symm j.1)
 
theorem nativeCut_pull (ap:Fin 4→Bool) (A:Matrix (FullIndex n) (FullIndex n) ℂ):
    pullMatrix (nativeCutMatrix ap A)=cutMatrix ap (pullMatrix A):=by
  ext i j
  simp [nativeCutMatrix,pullMatrix,cutMatrix,nativeSlot]
  ring

theorem nativeCut_real (ap:Fin 4→Bool) (A:Matrix (FullIndex n) (FullIndex n) ℂ)
    (h:nativeReal A):nativeReal (nativeCutMatrix ap A):=by
  ext i j
  rw [mul_jMatrix_apply,jMatrix_apply_mul]
  change A*jMatrix n=jMatrix n*A.map star at h
  have he:=congrFun (congrFun h i) j
  rw [mul_jMatrix_apply,jMatrix_apply_mul] at he
  change A i (jRev j)*jSign (jRev j)=jSign i*star (A (jRev i) j) at he
  change originalCut ap ((neutralSite n).symm i.1)*A i (jRev j)*
    originalCut ap ((neutralSite n).symm (jRev j).1)*jSign (jRev j)=
      jSign i*star (originalCut ap ((neutralSite n).symm (jRev i).1)*A (jRev i) j*
        originalCut ap ((neutralSite n).symm j.1))
  rw [show (jRev j).1=j.1 from rfl,show (jRev i).1=i.1 from rfl]
  simp only [StarMul.star_mul,original_cut_real]
  calc
    _ = originalCut ap ((neutralSite n).symm i.1)*originalCut ap ((neutralSite n).symm j.1)*
      (A i (jRev j)*jSign (jRev j)):=by ring
    _ = _:=by rw [he];ring

theorem ap_physical_commute (ap:Fin 4→Bool) (k:ℕ) (A:Config n) (δ:ℝ)
    (hδ:0≤δ) (h:loops A δ) (hq:loss δ<1) (v:Fields n):
    onFields (positiveProjection (apPhysicalRaw ap k A) (ap_raw_hermitian ap k A)) (gridJ physicalJ v)=
      gridJ physicalJ (onFields (positiveProjection (apPhysicalRaw ap k A) (ap_raw_hermitian ap k A)) v):=by
  rw [ap_positive_eq_reflected_native ap k A δ hδ h hq,←nativeCut_pull]
  exact native_commute (nativeCut_real ap _ (ap_occupied_real ap k A δ hδ h hq)) v

end XuGap.ActualStationaryAPPhysicalReality948
end
#print axioms XuGap.ActualStationaryAPPhysicalReality948.nativeCut_pull
#print axioms XuGap.ActualStationaryAPPhysicalReality948.nativeCut_real
#print axioms XuGap.ActualStationaryAPPhysicalReality948.ap_physical_commute
