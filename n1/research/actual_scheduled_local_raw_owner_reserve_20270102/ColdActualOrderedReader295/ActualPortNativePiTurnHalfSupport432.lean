import ActualPortNativeProperMirrorSiteCommute432
import ActualPortTargetMirrorSeam432
/-! Exact strict positive/past half exchange by the literal proper
time-plane turn, with an explicit one-site collar before the far
seam. This is not the continuum test-function error estimate. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Scroll YM.Lattice
noncomputable section
set_option maxHeartbeats 600000
variable {N:Side}
theorem actualPortNativePiTurnPositivePast432(x:Site N)
    (hx:2*((x 3).val+1)<N.val):
    (((actualPortNativeMirrorTurn432 (0:Cover)).mills N x) 3).valMinAbs<0:=by
  rw [actualPortNativePiTurnSite432]
  simp only [show (3:Axis)=3 from rfl,or_true,if_true]
  rw [ZMod.valMinAbs_def_pos,actualPortTargetMirrorVal432]
  have hv:=ZMod.val_lt (x 3)
  rw [if_neg (by omega)]
  omega

theorem actualPortNativePiTurnPastPositive432(x:Site N)
    (hx:N.val/2<(x 3).val):
    0≤(((actualPortNativeMirrorTurn432 (0:Cover)).mills N x) 3).valMinAbs:=by
  rw [actualPortNativePiTurnSite432]
  simp only [show (3:Axis)=3 from rfl,or_true,if_true]
  rw [ZMod.valMinAbs_nonneg_iff,actualPortTargetMirrorVal432]
  omega
end
end Paper
#print axioms Paper.actualPortNativePiTurnPositivePast432
#print axioms Paper.actualPortNativePiTurnPastPositive432
