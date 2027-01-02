import ActualPortTargetMirrorInvolution432
import ActualPortReflectionDegreePhase432
/-! Exact target reversing mirror on a native physical generator word,
expressed as the same ordered product of reflected linear vectors
with exterior reversal phase. Repeated generators are allowed. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.Lattice Matrix Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 900000
variable {N:Side}[LinearOrder (Tx N (Fin 3))]

def actualPortTargetMirrorVector432(i:Tx N (Fin 3)):Tx N (Fin 3)→ℂ:=
  ∑b:SpinIdx,actualPortTargetMirrorSpin432 b i.2.1 •
    Pi.single (Function.update i.1 3 (-1-i.1 3),b,i.2.2) 1

theorem actualPortTargetMirrorVectorGen432
    {θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))}
    (h:actualPortTargetIsMirror432 θ)(i:Tx N (Fin 3)):
    θ (actualPortGrassGen432 i)=ExteriorAlgebra.ι ℂ (actualPortTargetMirrorVector432 i):=by
  rcases i with ⟨x,b,a⟩
  rw [h.gluino]
  unfold actualPortTargetMirrorVector432
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  unfold actualPortGrassGen432
  congr 1
  funext p
  by_cases hp:p=(Function.update x 3 (-1-x 3),j,a) <;> simp [Pi.single_apply,hp]

theorem actualPortTargetMirrorWordReverse432
    {θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))}
    (h:actualPortTargetIsMirror432 θ)(w:List (Tx N (Fin 3))):
    θ ((w.map actualPortGrassGen432).prod)=
      actualPortExteriorWord432 ((w.map actualPortTargetMirrorVector432).reverse):=by
  induction w with
  | nil=>simp [h.one,actualPortExteriorWord432]
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons,h.mul,ih,actualPortTargetMirrorVectorGen432 h,
      List.reverse_cons,actualPortExteriorWordAppend432]
    simp [actualPortExteriorWord432]

theorem actualPortTargetMirrorOrderedPhase432
    {θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))}
    (h:actualPortTargetIsMirror432 θ)(w:List (Tx N (Fin 3))):
    θ ((w.map actualPortGrassGen432).prod)=
      actualPortExteriorReverseSign432 w.length •
      ((w.map fun i=>θ (actualPortGrassGen432 i)).prod):=by
  rw [actualPortTargetMirrorWordReverse432 h,actualPortExteriorReverse432,List.length_map]
  simp only [actualPortExteriorWord432,List.map_map,Function.comp_def,←actualPortTargetMirrorVectorGen432 h]

theorem actualPortTargetMirrorOldPhase432
    {θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))}
    (h:actualPortTargetIsMirror432 θ)(w:List (Tx N (Fin 3))):
    actualPortReflectDegreeChord432 w.length •
      (w.map fun i=>(-Complex.I) • θ (actualPortGrassGen432 i)).prod =
      (-1:ℂ)^w.length • θ ((w.map actualPortGrassGen432).prod):=by
  have hp (l:List (Tx N (Fin 3))):
      (l.map fun i=>(-Complex.I) • θ (actualPortGrassGen432 i)).prod=
      (-Complex.I)^l.length • (l.map fun i=>θ (actualPortGrassGen432 i)).prod:=by
    induction l with
    | nil=>simp
    | cons i l ih =>
      simp only [List.map_cons,List.prod_cons,List.length_cons,ih,smul_mul_smul_comm,pow_succ]
      rw [mul_comm]
  rw [hp,smul_smul,actualPortReflectDegreePhaseAfterSeam432,
    actualPortTargetMirrorOrderedPhase432 h,smul_smul]
end
end Paper
#print axioms Paper.actualPortTargetMirrorVectorGen432
#print axioms Paper.actualPortTargetMirrorWordReverse432
#print axioms Paper.actualPortTargetMirrorOrderedPhase432
#print axioms Paper.actualPortTargetMirrorOldPhase432
