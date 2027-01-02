import ActualPortNativeProperMirrorPlane432
import ActualPortTargetMirrorGeometry432
/-! Original proper pi turn on the physical matter grid, including
the half-site -1. It commutes with the target reflected partner site;
no approximation by reflection through x=0. -/
namespace Paper
open YM YM.CF YM.CF.Scroll YM.CF.Rush YM.Lattice
noncomputable section
set_option maxHeartbeats 650000
variable {N:Side}

theorem actualPortNativePiTurnFlee432(x:Cover):
    (actualPortNativeMirrorTurn432 (0:Cover)).flee x=
      fun i=>if i=0∨i=3 then -1-x i else x i:=by
  funext i
  fin_cases i <;> norm_num only [id_eq, Fin.reduceEq, or_true, true_or, or_false, false_or, if_true, if_false]
  · change -x 0+0+(-1)=-1-x 0
    ring
  · change x 1+0+0=x 1
    simp
  · change x 2+0+0=x 2
    simp
  · change -x 3+0+(-1)=-1-x 3
    ring

theorem actualPortNativePiTurnSite432(x:Site N):
    (actualPortNativeMirrorTurn432 (0:Cover)).mills N x=
      fun i=>if i=0∨i=3 then -1-x i else x i:=by
  conv_lhs => rw [←nat_true x,Shape.mill,actualPortNativePiTurnFlee432]
  funext i
  have hx:=congrFun (nat_true x) i
  change ((natural x i:ℤ):ZMod N.val)=x i at hx
  change ((if i=0∨i=3 then -1-natural x i else natural x i:ℤ):ZMod N.val)=_
  by_cases hi:i=0∨i=3 <;> simp [hi,hx]

theorem actualPortNativePiTurnMirrorCommute432(x:Site N):
    (actualPortNativeMirrorTurn432 (0:Cover)).mills N (YM.CF.Fixed.partnerSite N 3 x)=
      YM.CF.Fixed.partnerSite N 3 ((actualPortNativeMirrorTurn432 (0:Cover)).mills N x):=by
  rw [actualPortTargetMirrorMatter432,actualPortNativePiTurnSite432,actualPortNativePiTurnSite432,actualPortTargetMirrorMatter432]
  funext i
  fin_cases i <;> simp [actualPortTargetMirrorMatter432,Function.update]

end
end Paper
#print axioms Paper.actualPortNativePiTurnSite432
#print axioms Paper.actualPortNativePiTurnMirrorCommute432
