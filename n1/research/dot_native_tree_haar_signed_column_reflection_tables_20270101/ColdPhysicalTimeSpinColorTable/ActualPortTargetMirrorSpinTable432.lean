import ActualPortNativeChiralCharge432
import YM.CF.Mir.Spin
/-! Exact time-axis native spin sign in the Fourier reflection;
physical site, AP seam, orientation reversal still have to be
combined at the actual whole word. -/
namespace Paper
open YM.CF Matrix Complex
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def actualPortTargetMirrorSpin432:Op SpinIdx:= -(actualPortTargetChargeLight432*gammaOp 3)

theorem actualPortTargetMirrorSpinTable432 :
    actualPortTargetMirrorSpin432= !![0,0,0,-1;0,0,1,0;0,1,0,0;-1,0,0,0]:=by
  ext a b; simp only [actualPortTargetMirrorSpin432,Matrix.neg_apply,Matrix.mul_apply];
  fin_cases a <;> fin_cases b <;>
    simp [actualPortTargetChargeLight432,gammaOp,Fin.sum_univ_four]

theorem actualPortNativeMirrorSpinTable432 :
    -(YM.CF.Mir.pin (3:Fin 4))= !![0,0,1,0;0,0,0,1;-1,0,0,0;0,-1,0,0]:=by
  ext a b; simp only [YM.CF.Mir.pin,Matrix.neg_apply,Matrix.mul_apply];
  fin_cases a <;> fin_cases b <;>
    simp [gammaOp,grading,Fin.sum_univ_four]

theorem actualPortReflectColorPair432(a b:Fin 3):
    (∑c:Fin 3,∑d:Fin 3,
      star (actualPortAdjointLightMajoranaIntertwiner432 a c)*
      YM.CF.SU.Pair.pairing c d*
      star (actualPortAdjointLightMajoranaIntertwiner432 b d))=(1:Op (Fin 3)) a b:=by
  have hr:(starRingEnd ℂ) YM.CF.SU.rt=YM.CF.SU.rt:=YM.CF.SU.rt_star
  have h:YM.CF.SU.rt^2=2:=by rw [pow_two,YM.CF.SU.rt_sq]
  fin_cases a <;> fin_cases b <;>
    simp [actualPortAdjointLightMajoranaIntertwiner432,actualPortAdjointLightIntertwiner432,
      YM.CF.SU.Pair.pairing,Fin.sum_univ_three,Matrix.one_apply,hr] <;>
    ring_nf <;> (try simp only [Complex.I_sq,h, map_ofNat]) <;> norm_num [show Complex.I^4=1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq];norm_num]

end
end Paper
#print axioms Paper.actualPortTargetMirrorSpinTable432
#print axioms Paper.actualPortNativeMirrorSpinTable432
#print axioms Paper.actualPortReflectColorPair432
