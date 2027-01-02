import ActualPortNativePiTurnMirrorWord432
import ActualPortTargetMirrorWordReversal432
/-! Exact cancellation of the old selected-cut per-gluino reflection
phase by the one actual proper π turn. The original degree chord and
the exterior reverse-order sign are retained explicitly. No phase is
separately imposed on a field or its expectation. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.Lattice Matrix Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
variable {N:Side}[LinearOrder (Tx N (Fin 3))]
theorem actualPortNativePiTurnOldMirrorCancel432
    {θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))}
    (h:actualPortTargetIsMirror432 θ)(d:Site N)(w:List (Tx N (Fin 3))):
    actualPortNativePiTurnGrass432 d
      (actualPortReflectDegreeChord432 w.length •
        (w.map fun i=>(-Complex.I) • θ (actualPortGrassGen432 i)).prod)=
      θ (actualPortNativePiTurnGrass432 d ((w.map actualPortGrassGen432).prod)):=by
  rw [actualPortTargetMirrorOldPhase432 h,map_smul,actualPortNativePiTurnMirrorWordAnti432 h]
end
end Paper
#print axioms Paper.actualPortNativePiTurnOldMirrorCancel432
