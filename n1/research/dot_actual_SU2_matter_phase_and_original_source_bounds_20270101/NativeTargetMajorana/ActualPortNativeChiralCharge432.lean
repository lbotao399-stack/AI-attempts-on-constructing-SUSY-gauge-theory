import ActualPortMajoranaQuadraticCongruence432
import ActualPortMatterSlotFrameReindex432
import YM.CF.Lattice.Slow

/-! The sign in the literal Paper charge matrix differs from the old
native SpinJ by chirality. For the SU2 port fullM is constant, so the
target spin/color charge form rebinds exactly to the native Cfield
times grading after the same site/spin/color basis transformation. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 800000

def actualPortTargetChargeLight432 : Op SpinIdx :=
  !![0,1,0,0;-1,0,0,0;0,0,0,-1;0,0,1,0]

theorem actualPortTargetChargeGrading432 :
    actualPortTargetChargeLight432=spinJ*grading := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualPortTargetChargeLight432,spinJ,grading,Matrix.mul_apply,Fin.sum_univ_four]

theorem actualPortNativeCfieldReindex432 (N:Side)(v:Site N→Vect):
    actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (Cfield v) =
      jump (Equiv.refl (Site N))
        (fun _=>spinJ ⊗ₖ YM.CF.SU.Pair.pairing) := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  change Cfield v (x,s,(0,a)) (y,t,(0,b))=_
  simp [Cfield,localPair,YM.CF.SU.Pair.fullM,YM.CF.SU.Pair.pairM,
    jump_apply,Matrix.kronecker_apply]

theorem actualPortFullChiralPair432 (N:Side)(v:Site N→Vect):
    actualIndexReindex432 (actualPortMatterFieldEquiv432 N)
      (Cfield v * spin N YM.CF.SU.Slot grading) =
      jump (Equiv.refl (Site N))
        (fun _=>actualPortTargetChargeLight432 ⊗ₖ YM.CF.SU.Pair.pairing) := by
  rw [map_mul,actualPortNativeCfieldReindex432,actualPortMatterSpinReindex432]
  unfold spin
  rw [jump_mul]
  simp only [Equiv.refl_trans,Equiv.refl_apply,op_kron_mul,mul_one,actualPortTargetChargeGrading432]

def actualPortMajoranaFieldRaw432 (N:Side):Op (Tx N (Fin 3)) :=
  jump (Equiv.refl (Site N))
    (fun _ => (1:Op SpinIdx) ⊗ₖ actualPortAdjointLightMajoranaIntertwiner432)

theorem actualPortFullChiralCongruence432 (N:Side)(v:Site N→Vect):
    (actualPortMajoranaFieldRaw432 N)ᵀ *
      spin N (Fin 3) actualPortTargetChargeLight432 *
        actualPortMajoranaFieldRaw432 N =
      actualIndexReindex432 (actualPortMatterFieldEquiv432 N)
        (Cfield v * spin N YM.CF.SU.Slot grading) := by
  rw [actualPortFullChiralPair432]
  unfold actualPortMajoranaFieldRaw432 spin
  simp only [jump_replicate,←Matrix.kroneckerMap_transpose,transpose_one,op_kron_mul,one_mul,mul_one]
  rw [actualPortAdjointLightMajoranaIntertwinerPair432]

end
end Paper
#print axioms Paper.actualPortTargetChargeGrading432
#print axioms Paper.actualPortNativeCfieldReindex432
#print axioms Paper.actualPortFullChiralPair432
#print axioms Paper.actualPortFullChiralCongruence432
