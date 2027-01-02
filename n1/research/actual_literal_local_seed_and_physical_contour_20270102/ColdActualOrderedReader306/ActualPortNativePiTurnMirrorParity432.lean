import ActualPortNativePiTurnMirrorGen432
import ActualPortTargetGrassParity432
/-! Exact full exterior-algebra proper-turn and reversing mirror
intertwining, through the actual degree parity involution. Applies to
all polynomials, constants and mixed parity; no homogeneous word
assumption or independent fitted phase. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.Lattice Matrix Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000
variable {N:Side}[LinearOrder (Tx N (Fin 3))]
theorem actualPortTargetMirrorNeg432
    {θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))}
    (h:actualPortTargetIsMirror432 θ)(O:actualPortGrass432 (Tx N (Fin 3))):θ (-O)=-(θ O):=by
  simpa using h.smul (-1:ℂ) O

theorem actualPortNativePiTurnMirrorParity432
    {θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))}
    (h:actualPortTargetIsMirror432 θ)(d:Site N)
    (O:actualPortGrass432 (Tx N (Fin 3))):
    θ (actualPortNativePiTurnGrass432 d O)=
      actualPortNativePiTurnGrass432 d (θ (actualPortGrassParity432 O)):=by
  induction O using ExteriorAlgebra.induction with
  | algebraMap z =>
    rw [show algebraMap ℂ (actualPortGrass432 (Tx N (Fin 3))) z=z • (1:actualPortGrass432 (Tx N (Fin 3))) by simp [Algebra.smul_def]]
    simp only [map_smul,map_one,h.smul,h.one]
  | ι v =>
    have hv:v=∑i:Tx N (Fin 3),v i • (Pi.single i 1:Tx N (Fin 3)→ℂ):=by
      ext i
      simp [Pi.single_apply]
    rw [hv,map_sum,map_sum,actualPortTargetMirrorSum432 h,map_sum,actualPortTargetMirrorSum432 h,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [map_smul,h.smul]
    have he:ExteriorAlgebra.ι ℂ (Pi.single i (1:ℂ))=actualPortGrassGen432 i:=by
      unfold actualPortGrassGen432
      congr 1
      funext p
      by_cases hp:p=i <;> simp [Pi.single_apply,hp]
    rw [he,actualPortGrassParityGen432,actualPortTargetMirrorNeg432 h,map_neg]
    rcases i with ⟨x,b,a⟩
    rw [actualPortNativePiTurnMirrorGenAnti432 h]
  | mul x y hx hy=>rw [map_mul,h.mul,hx,hy,map_mul,h.mul,map_mul]
  | add x y hx hy=>rw [map_add,h.add,hx,hy,map_add,h.add,map_add]
theorem actualPortNativePiTurnMirrorParityCancel432
    {θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))}
    (h:actualPortTargetIsMirror432 θ)(d:Site N)
    (O R:actualPortGrass432 (Tx N (Fin 3)))
    (hR:R=θ (actualPortGrassParity432 O)):
    actualPortNativePiTurnGrass432 d R=
      θ (actualPortNativePiTurnGrass432 d O):=by
  rw [hR,actualPortNativePiTurnMirrorParity432 h d O]

end
end Paper
#print axioms Paper.actualPortTargetMirrorNeg432
#print axioms Paper.actualPortNativePiTurnMirrorParity432

#print axioms Paper.actualPortNativePiTurnMirrorParityCancel432
