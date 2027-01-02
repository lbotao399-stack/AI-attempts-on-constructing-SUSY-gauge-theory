import ActualPortNativePiTurnMirrorWord432
/-! Exact finite coefficient extension of the actual signed proper-turn
anti-intertwining, preserving multiplicity and odd/even word sign. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.Lattice Matrix Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 700000
variable {N:Side}[LinearOrder (Tx N (Fin 3))]
theorem actualPortNativePiTurnMirrorPolynomial432
    {θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))}
    (h:actualPortTargetIsMirror432 θ)(d:Site N)
    {ι:Type*}[Fintype ι](c:ι→ℂ)(w:ι→List (Tx N (Fin 3))):
    θ (actualPortNativePiTurnGrass432 d
      (∑j:ι,c j • (((w j).map actualPortGrassGen432).prod)))=
      ∑j:ι,(star (c j)*(-1:ℂ)^(w j).length) •
        actualPortNativePiTurnGrass432 d (θ (((w j).map actualPortGrassGen432).prod)):=by
  rw [map_sum,actualPortTargetMirrorSum432 h]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul,h.smul,actualPortNativePiTurnMirrorWordAnti432 h,smul_smul]
end
end Paper
#print axioms Paper.actualPortNativePiTurnMirrorPolynomial432
