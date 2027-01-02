import ActualPortNativePiTurnMirrorWord432
import ActualPortNativePiTurnMirrorLinks432
import ActualPortTargetProperShapeNormalized432
/-! Exact signed reflection-pair covariance under the one actual
proper pi-turn. The sign is tied to the literal reflected word degree;
both measured and heat marks receive the same spin and gauge action. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.Lattice Matrix
open scoped Classical BigOperators ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 900000
local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩
variable {N:Side}[LinearOrder (Tx N (Fin 3))]
theorem actualPortNativePiTurnMirrorPairWord432
    {θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))}
    (h:actualPortTargetIsMirror432 θ)(d:Site N)
    (w:List (Tx N (Fin 3)))(O:actualPortGrass432 (Tx N (Fin 3))):
    actualPortNativePiTurnGrass432 d (θ ((w.map actualPortGrassGen432).prod)*O)=
      (-1:ℂ)^w.length •
      (θ (actualPortNativePiTurnGrass432 d ((w.map actualPortGrassGen432).prod))*
        actualPortNativePiTurnGrass432 d O):=by
  rw [map_mul,actualPortNativePiTurnMirrorWordAnti432 h d w,smul_mul_assoc,smul_smul]
  have hs:(-1:ℂ)^w.length*(-1:ℂ)^w.length=1:=by rw [←mul_pow];simp
  rw [hs,one_smul]

theorem actualPortTargetPiTurnShapeMark432(d:Site N)
    (F:TargetNativeGaugeField (N*2)→actualPortGrass432 (Tx N (Fin 3)))
    (V:TargetNativeGaugeField (N*2)):
    actualPortTargetShapeMarked432 (actualPortNativeMirrorTurn432 (0:Cover))
      (actualPortNativePiTurnSpin432 (0:Axis) timeAxis) d F V=
      actualPortNativePiTurnGrass432 d
        (F (actualPortTargetProperShapeGauge432 N (actualPortNativeMirrorTurn432 (0:Cover)) V)):=rfl
end
end Paper
#print axioms Paper.actualPortNativePiTurnMirrorPairWord432
#print axioms Paper.actualPortTargetPiTurnShapeMark432
