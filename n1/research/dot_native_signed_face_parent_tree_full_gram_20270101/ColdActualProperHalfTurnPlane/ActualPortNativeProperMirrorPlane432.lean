import ActualPortNativeProperShape432
/-! Exact original proper half-turn temporal coordinate and translation
of the half-site reflection plane. Native Shape.flee includes −1 on
flipped matter axes, unlike the doubled raw gauge coordinate. -/
namespace Paper
open YM YM.CF YM.CF.Scroll YM.Lattice
noncomputable section

def actualPortNativeMirrorTurn432(t:Cover):Shape:=
  ⟨Signed.mirror (0:Axis)*Signed.mirror timeAxis,t⟩

theorem actualPortNativeMirrorTurnTime432(t x:Cover):
    (actualPortNativeMirrorTurn432 t).flee x timeAxis= -x timeAxis+t timeAxis-1:=by
  change -x timeAxis+t timeAxis+(-1)=-x timeAxis+t timeAxis-1
  rw [sub_eq_add_neg]

theorem actualPortNativeMirrorTurnNodeTime432(t x:Cover):
    (actualPortNativeMirrorTurn432 t).motion (2 • x+1) timeAxis=
      2*((actualPortNativeMirrorTurn432 t).flee x timeAxis)+1:=by
  rw [Shape.mote]
  simp only [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul]
  rfl

theorem actualPortNativeMirrorPlaneTranslation432(K x:ℤ):
    (-1-(x-(K+1)))+(K+1)=2*K+1-x:=by ring

theorem actualPortNativeOddMirrorPlane432(m k:ℤ):
    (2*m+1)*(2*k+1)=2*(2*m*k+m+k)+1:=by ring

end
end Paper
#print axioms Paper.actualPortNativeMirrorTurnTime432
#print axioms Paper.actualPortNativeMirrorTurnNodeTime432
#print axioms Paper.actualPortNativeMirrorPlaneTranslation432
#print axioms Paper.actualPortNativeOddMirrorPlane432
