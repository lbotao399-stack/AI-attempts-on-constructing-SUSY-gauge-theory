import ActualPortNativePiTurnMirrorGen432
/-! Exact ordered arbitrary word anti-intertwining. One literal
proper pi-turn and target reversing mirror, retaining parity sign. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.Lattice Matrix
open scoped Classical BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 800000
variable {N:Side}[LinearOrder (Tx N (Fin 3))]
theorem actualPortNativePiTurnMirrorWordAnti432
    {θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))}
    (h:actualPortTargetIsMirror432 θ)(d:Site N)(w:List (Tx N (Fin 3))):
    θ (actualPortNativePiTurnGrass432 d ((w.map actualPortGrassGen432).prod))=
      (-1:ℂ)^w.length •
      actualPortNativePiTurnGrass432 d (θ ((w.map actualPortGrassGen432).prod)):=by
  induction w with
  | nil => simp [h.one]
  | cons i w ih =>
    rcases i with ⟨x,b,c⟩
    simp only [List.map_cons,List.prod_cons,List.length_cons,map_mul,h.mul]
    rw [ih,actualPortNativePiTurnMirrorGenAnti432 h d x b c,smul_mul_assoc,mul_neg,smul_neg,pow_succ,mul_neg,mul_one,neg_smul]
end
end Paper
#print axioms Paper.actualPortNativePiTurnMirrorWordAnti432
