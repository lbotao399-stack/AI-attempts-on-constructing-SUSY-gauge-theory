import ActualPortTargetMirrorSpinTable432
import YM.CF.Lattice.Reference
/-! Exact old native time reflection spin contraction reduced to
four-dimensional scalar tables. All color/site factors can be
handled separately, no 144-case full field elaboration. -/
namespace Paper
open YM YM.CF YM.CF.Lat Matrix Finset
open scoped BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000

theorem actualPortReflectLowerSpin432(b d:SpinIdx)(hb:b∉plusHalf):
    (∑q:SpinIdx,star (if q∉plusHalf then spinJ b q else 0)*
      (-(YM.CF.Mir.pin (3:Axis)) d q))=actualPortTargetMirrorSpin432 d b:=by
  rw [actualPortTargetMirrorSpinTable432]
  have hp:-(YM.CF.Mir.pin (3:Axis))=
    (!![0,0,1,0;0,0,0,1;-1,0,0,0;0,-1,0,0]:Op SpinIdx):=actualPortNativeMirrorSpinTable432
  simp only [←Matrix.neg_apply,hp]
  fin_cases b <;> fin_cases d <;>
    simp_all [plusHalf,spinJ,Fin.sum_univ_four]

theorem actualPortReflectUpperSpin432(b d:SpinIdx)(hb:b∈plusHalf):
    (∑q:SpinIdx,star (-(YM.CF.Mir.pin (3:Axis)) q b)*
      (if d∉plusHalf then spinJ q d else 0))=actualPortTargetMirrorSpin432 d b:=by
  rw [actualPortTargetMirrorSpinTable432]
  have hp:-(YM.CF.Mir.pin (3:Axis))=
    (!![0,0,1,0;0,0,0,1;-1,0,0,0;0,-1,0,0]:Op SpinIdx):=actualPortNativeMirrorSpinTable432
  simp only [←Matrix.neg_apply,hp]
  fin_cases b <;> fin_cases d <;>
    simp_all [plusHalf,spinJ,Fin.sum_univ_four]
end
end Paper
#print axioms Paper.actualPortReflectLowerSpin432
#print axioms Paper.actualPortReflectUpperSpin432
