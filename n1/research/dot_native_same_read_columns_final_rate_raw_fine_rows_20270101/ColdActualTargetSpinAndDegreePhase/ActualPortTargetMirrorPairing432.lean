import ActualPortTargetMirrorSpinTable432
/-! Literal native target mirror spin is real involutive and
anti-symplectic for the actual target charge. The latter sign
compensates reversal of a two-generator contraction, rather than
adding an arbitrary second contact. -/
namespace Paper
open YM.CF Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 500000

theorem actualPortTargetMirrorSpinReal432 (i j:SpinIdx):
    star (actualPortTargetMirrorSpin432 i j)=actualPortTargetMirrorSpin432 i j:=by
  rw [actualPortTargetMirrorSpinTable432]
  fin_cases i <;> fin_cases j <;> simp

theorem actualPortTargetMirrorSpinSquare432:
    actualPortTargetMirrorSpin432*actualPortTargetMirrorSpin432=1:=by
  rw [actualPortTargetMirrorSpinTable432]
  ext i j
  simp only [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four,Matrix.one_apply]

theorem actualPortTargetMirrorSpinCharge432:
    actualPortTargetMirrorSpin432*actualPortTargetChargeLight432*actualPortTargetMirrorSpin432ᵀ=
      -actualPortTargetChargeLight432:=by
  rw [actualPortTargetMirrorSpinTable432]
  ext i j
  simp only [Matrix.mul_apply,Matrix.neg_apply,Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [actualPortTargetChargeLight432,Fin.sum_univ_four]
end
end Paper
#print axioms Paper.actualPortTargetMirrorSpinReal432
#print axioms Paper.actualPortTargetMirrorSpinSquare432
#print axioms Paper.actualPortTargetMirrorSpinCharge432
