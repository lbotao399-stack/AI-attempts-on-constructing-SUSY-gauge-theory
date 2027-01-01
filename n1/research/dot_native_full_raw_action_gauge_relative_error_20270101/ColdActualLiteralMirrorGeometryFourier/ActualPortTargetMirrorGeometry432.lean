import ActualPortDoubledNativeLinks432
import YM.CF.Fixed.Geometry

/-! Exact geometric rebind of the literal target doubled reflection
formulas to original Fixed. The time is axis 3; all coordinate
identities are stated for arbitrary axis. No spin or parity identity
is implied. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Cube YM.CF.SU YM.CF.Lat
noncomputable section
set_option maxHeartbeats 350000

theorem actualPortTargetMirrorAct432 {R:Type*}[AddCommGroup R](i:Axis)(x:Four R):
    (Signed.mirror i).act x=Function.update x i (-x i):=by
  ext j
  by_cases h:i=j
  · subst j
    simp [Signed.mirror,Signed.act]
  · simp [Signed.mirror,Signed.act,h,Ne.symm h]

theorem actualPortTargetMirrorMatter432(N:Side)(i:Axis)(x:Site N):
    YM.CF.Fixed.partnerSite N i x=Function.update x i (-1-x i):=by
  unfold YM.CF.Fixed.partnerSite YM.CF.Scroll.Shape.mills
  rw [YM.CF.Fixed.mirror_flee]
  simp only [Signed.act_zero,zero_sub,map_neg,wrap_step]
  unfold affine
  rw [actualPortTargetMirrorAct432]
  ext j
  by_cases h:i=j
  · subst j
    simp [step,sub_eq_add_neg,add_comm]
  · simp [step,h,Ne.symm h]

def actualPortTargetMirrorLinks432 {N:Side}(i:Axis)(U:TargetNativeGaugeField N):TargetNativeGaugeField N:=
  fun e=>if e.2=i then (U (Function.update (e.1+step i) i (-((e.1+step i:Site N) i)),i))⁻¹
    else U (Function.update e.1 i (-e.1 i),e.2)

theorem actualPortTargetMirrorLinksExact432(N:Side)(i:Axis)(U:Bkg (More N)):
    actualPortNativeGaugeField432 (YM.CF.Fixed.reflConfig N i U)=
      actualPortTargetMirrorLinks432 i (actualPortNativeGaugeField432 U):=by
  funext e
  rcases e with ⟨x,j⟩
  unfold actualPortNativeGaugeField432 actualPortTargetMirrorLinks432 YM.CF.Fixed.reflConfig pull affine
  rw [add_zero]
  by_cases h:j=i
  · subst j
    have hx:(Signed.mirror i).act (x+step i)=(Signed.mirror i).act x-step i:=by
      ext a
      by_cases ha:a=i
      · subst a; simp [Signed.mirror,Signed.act,step,sub_eq_add_neg,add_comm]
      · simp [Signed.mirror,Signed.act,step,ha,Ne.symm ha]
    rw [if_pos rfl,←actualPortTargetMirrorAct432,hx]
    simp [posDir,Step.rotate,Signed.mirror,Step.read,Step.used,map_inv]
  · rw [if_neg h,←actualPortTargetMirrorAct432]
    simp [posDir,Step.rotate,Signed.mirror,Step.read,Step.used,h,Ne.symm h]

end
end Paper
#print axioms Paper.actualPortTargetMirrorAct432
#print axioms Paper.actualPortTargetMirrorMatter432
#print axioms Paper.actualPortTargetMirrorLinksExact432
