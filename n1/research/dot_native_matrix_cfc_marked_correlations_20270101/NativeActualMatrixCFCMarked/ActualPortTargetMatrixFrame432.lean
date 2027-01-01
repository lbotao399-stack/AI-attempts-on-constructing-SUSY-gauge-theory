import ActualPortDoubledNativeLinks432
import ActualPortAdjointColorHom432

/-! Literal target defining-matrix adjoint representation and actual
doubled two-link Wilson frame, independent of any probability law. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 600000

def actualPortTargetMatrixAdjointHom432 : TargetMatrixSU2→*UNI (Fin 3) :=
  actualPortRealColorHom432.comp actualPortSU2MatrixEquiv432.symm.toMonoidHom

theorem actualPortTargetMatrixAdjointLiteral432 (g:TargetMatrixSU2):
    (actualPortTargetMatrixAdjointHom432 g).val=actualPortTargetAdjoint432 g:=by
  have h:=actualPortRealColorHomLiteral432 (actualPortSU2MatrixEquiv432.symm g)
  simpa [actualPortTargetMatrixAdjointHom432] using h

theorem actualPortTargetMatrixFrameTransport432 {N:Side}
    (U:YM.Wilson.Config YM.CF.SU.group N)(d:Site N):
    frame actualPortTargetMatrixAdjointHom432 (actualPortNativeGaugeField432 U) d=
      frame actualPortRealColorHom432 U d:=by
  have hT:shift actualPortTargetMatrixAdjointHom432 (actualPortNativeGaugeField432 U) d=
      shift actualPortRealColorHom432 U d:=by
    funext i
    unfold shift
    congr 1
  simp only [frame,hT]

theorem actualPortTargetMatrixFineFrame432 {N:Side}
    (U:YM.Wilson.Config YM.CF.SU.group (More N))(d:Site N):
    frame actualPortTargetMatrixAdjointHom432
      (actualPortTargetFineLink432 (actualPortNativeGaugeField432 U)) d=
        frame actualPortRealColorHom432 (links U) d:=by
  rw [←actualPortDoubledNativeLinks432 U,actualPortTargetMatrixFrameTransport432]

end
end Paper
#print axioms Paper.actualPortTargetMatrixAdjointLiteral432
#print axioms Paper.actualPortTargetMatrixFrameTransport432
#print axioms Paper.actualPortTargetMatrixFineFrame432
