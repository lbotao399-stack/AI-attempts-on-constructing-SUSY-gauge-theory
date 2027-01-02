import ActualPortNativeProperMirrorSiteCommute432
import ActualPortTargetMirrorSeam432
/-! Actual half-site proper pi turn about the (0,time) plane (zero
translation). Its two flipped canonical coordinates each wind -1,
so original AP payA is exactly +1, not a freely chosen phase. -/
namespace Paper
open YM YM.CF YM.CF.Scroll YM.CF.Rush YM.Lattice Finset
noncomputable section
set_option maxHeartbeats 800000
variable {N:Side}
theorem actualPortNativePiTurnRent432(x:Site N):
    (actualPortNativeMirrorTurn432 (0:Cover)).rent x=
      fun i=>if i=0∨i=3 then (-1:ℤ) else 0:=by
  let a:=actualPortNativeMirrorTurn432 (0:Cover)
  funext i
  have h:=congrFun (a.vibes x) i
  change (natural (a.mills N x)) i+N.val • (a.rent x i)=(a.flee (natural x)) i at h
  unfold a at h
  rw [actualPortNativePiTurnSite432,actualPortNativePiTurnFlee432] at h
  simp only [natural,nsmul_eq_mul,Pi.add_apply] at h
  have hN:(N.val:ℤ)≠0:=by exact_mod_cast N.property.ne'
  by_cases hi:i=0∨i=3
  · simp only [hi,if_true] at h ⊢
    rw [actualPortTargetMirrorVal432] at h
    have hv:=ZMod.val_lt (x i)
    have hv' : ((N.val-1-(x i).val:ℕ):ℤ)=(N.val:ℤ)-1-((x i).val:ℤ):=by omega
    rw [hv'] at h
    apply mul_left_cancel₀ hN
    linarith
  · simp only [hi,if_false] at h ⊢
    apply mul_left_cancel₀ hN
    linarith

theorem actualPortNativePiTurnPayA432(x:Site N):
    (actualPortNativeMirrorTurn432 (0:Cover)).payA x=1:=by
  unfold Shape.payA fee
  rw [actualPortNativePiTurnRent432,Fin.prod_univ_four]
  norm_num [show (2:Axis)≠0 by decide,show (2:Axis)≠3 by decide,show (1:Axis)≠3 by decide]
end
end Paper
#print axioms Paper.actualPortNativePiTurnFlee432
#print axioms Paper.actualPortNativePiTurnRent432
#print axioms Paper.actualPortNativePiTurnPayA432
