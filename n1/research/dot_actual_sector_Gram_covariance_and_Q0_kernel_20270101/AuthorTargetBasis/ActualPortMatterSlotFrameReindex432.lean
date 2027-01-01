import ActualPortIndexReindex432
import ActualPortAdjointColorHom432
import ActualPortColorBasisFullOverlap432

/-! Exact elimination of the native Fin 1 matter factor, followed by
the actual real-Pauli color basis change. The original Wilson and overlap
operators are transported, not replaced by a new operator. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
open scoped Matrix.Norms.L2Operator Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1000000

def actualPortMatterFieldEquiv432 (N:Side): Tx N (Fin 3)≃Tx N YM.CF.SU.Slot :=
  (Equiv.refl (Site N)).prodCongr ((Equiv.refl SpinIdx).prodCongr actualPortSlotEquiv432.symm)

theorem actualPortMatterShiftReindex432 {N:Side}(U:RLink N YM.CF.SU.E)(cut:Site N)(i:Axis):
    actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (shift YM.CF.SU.matter U cut i)=
      shift actualPortSymmetricSquareHom432 U cut i := by
  ext ⟨x,s,c⟩ ⟨y,t,b⟩
  change shift YM.CF.SU.matter U cut i (x,s,(0,c)) (y,t,(0,b))=_
  unfold shift
  simp only [jump_apply]
  by_cases h:advance i x=y
  · simp only [h,if_true]
    unfold hop color
    simp [Matrix.smul_apply,Matrix.kronecker_apply,YM.CF.SU.matter_matrix,YM.CF.SU.triple,actualPortSymmetricSquareHom432]
  · simp [h]

theorem actualPortMatterSpinReindex432 (N:Side)(A:Op SpinIdx):
    actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (spin N YM.CF.SU.Slot A)=spin N (Fin 3) A := by
  ext ⟨x,s,c⟩ ⟨y,t,b⟩
  change spin N YM.CF.SU.Slot A (x,s,(0,c)) (y,t,(0,b))=_
  simp [spin,jump_apply,Matrix.kronecker_apply,Matrix.one_apply]

theorem actualPortMatterWilsonReindex432 {N:Side}(U:RLink N YM.CF.SU.E)(cut:Site N):
    actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (frame YM.CF.SU.matter U cut).H0=
      (frame actualPortSymmetricSquareHom432 U cut).H0 := by
  unfold WilsonFrame.H0 WilsonFrame.inc WilsonFrame.lap WilsonFrame.diff
  simp only [map_add,map_neg,map_one,map_sum,map_sub,map_smul,map_mul,actualIndexReindexStar432]
  change -1 + ∑ i, (1 - (1/2:ℝ) •
      (actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (shift YM.CF.SU.matter U cut i) +
        star (actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (shift YM.CF.SU.matter U cut i))) +
      actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (spin N YM.CF.SU.Slot (gammaOp i)) *
      ((1/2:ℝ) • (actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (shift YM.CF.SU.matter U cut i) -
        star (actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (shift YM.CF.SU.matter U cut i))))) = _
  simp only [actualPortMatterShiftReindex432,actualPortMatterSpinReindex432]
  rfl

theorem actualPortMatterHermitianReindex432 {N:Side}(U:RLink N YM.CF.SU.E)(cut:Site N):
    actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (frame YM.CF.SU.matter U cut).H=
      (frame actualPortSymmetricSquareHom432 U cut).H := by
  unfold WilsonFrame.H
  rw [map_mul,actualPortMatterWilsonReindex432]
  change actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (spin N YM.CF.SU.Slot grading)*_ = _
  rw [actualPortMatterSpinReindex432]
  rfl

theorem actualPortMatterOverlapReindex432 {N:Side}(U:RLink N YM.CF.SU.E)(cut:Site N)
    (h:Safe (frame YM.CF.SU.matter U cut).H):
    actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (frame YM.CF.SU.matter U cut).overlap=
      (frame actualPortSymmetricSquareHom432 U cut).overlap := by
  unfold WilsonFrame.overlap
  simp only [map_smul,map_add,map_one,map_mul]
  rw [actualIndexReindexPolarity432 _ _ h,actualPortMatterHermitianReindex432]
  change (1/2:ℝ) • (1+actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (spin N YM.CF.SU.Slot grading)*_) = _
  rw [actualPortMatterSpinReindex432]
  rfl

theorem actualPortMatterRealOverlap432 {N:Side}(U:RLink N YM.CF.SU.E)(cut:Site N)
    (h:Safe (frame YM.CF.SU.matter U cut).H):
    twist (actualPortColorChange432 N actualPortColorPauliUnitary432)
      (actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (frame YM.CF.SU.matter U cut).overlap)=
      (frame actualPortRealColorHom432 U cut).overlap := by
  rw [actualPortMatterOverlapReindex432 U cut h]
  apply actualPortColorChangeFullOverlap432 actualPortColorPauliUnitary432 actualPortSymmetricSquareHom432 actualPortRealColorHom432
  · intro g
    rfl
  · rw [← actualPortMatterHermitianReindex432]
    exact actualIndexSafeReindex432 _ _ h

end
end Paper
#print axioms Paper.actualPortMatterShiftReindex432
#print axioms Paper.actualPortMatterSpinReindex432
#print axioms Paper.actualPortMatterOverlapReindex432
#print axioms Paper.actualPortMatterRealOverlap432
