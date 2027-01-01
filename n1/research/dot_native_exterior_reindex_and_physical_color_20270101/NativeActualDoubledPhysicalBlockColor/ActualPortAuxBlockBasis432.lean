import ActualPortGrassmannCongruence432
import ActualPortBerezinCovariance432
import ActualPortMajoranaFieldBerezin432
import ActualPortNativeTargetGaussian432

/-! Exact full doubled auxiliary basis change. The same color basis is
applied to sigma and lambda, and the same physical charge and quadratic
form occur in every block; the constant determinant is squared. This
retains arbitrary mixed exterior insertions, not just the vacuum. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 800000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]

def actualPortAuxBlockKernel432(A B:Op n):Op (n⊕n):=
  fromBlocks (-A) A A (B-A)

def actualPortAuxBlockBasis432(S:Op n):Op (n⊕n):=
  fromBlocks S 0 0 S

theorem actualPortAuxBlockCongruence432(S A B:Op n):
    (actualPortAuxBlockBasis432 S)ᵀ*actualPortAuxBlockKernel432 A B*
      actualPortAuxBlockBasis432 S=
    actualPortAuxBlockKernel432 (Sᵀ*A*S) (Sᵀ*B*S):=by
  unfold actualPortAuxBlockBasis432 actualPortAuxBlockKernel432
  rw [fromBlocks_transpose,transpose_zero,fromBlocks_multiply,fromBlocks_multiply]
  simp only [zero_mul,mul_zero,add_zero,zero_add]
  congr 1 <;> noncomm_ring

theorem actualPortAuxBlockBasisDet432(S:Op n):
    det (actualPortAuxBlockBasis432 S)=det S*det S:=by
  simp [actualPortAuxBlockBasis432,det_fromBlocks_zero₁₂]

theorem actualPortAuxBlockBerezin432(S A B:Op n)(O:actualPortGrass432 (n⊕n)):
    actualPortBerezinLight432
      (actualPortGrassGaussian432 (actualPortAuxBlockKernel432 (Sᵀ*A*S) (Sᵀ*B*S))*
        ExteriorAlgebra.map ((actualPortAuxBlockBasis432 S)ᵀ).toLin' O)=
      (det S*det S)*actualPortBerezinLight432
        (actualPortGrassGaussian432 (actualPortAuxBlockKernel432 A B)*O):=by
  rw [←actualPortAuxBlockCongruence432]
  let T:=actualPortAuxBlockBasis432 S
  have hg:=actualPortGrassMapGaussian432 Tᵀ (actualPortAuxBlockKernel432 A B)
  rw [transpose_transpose] at hg
  rw [←hg]
  change actualPortBerezinLight432
    (ExteriorAlgebra.map (Tᵀ).toLin' (actualPortGrassGaussian432 (actualPortAuxBlockKernel432 A B))*
      ExteriorAlgebra.map (Tᵀ).toLin' O)=_
  rw [←map_mul,actualPortBerezinMapApply432,LinearMap.det_toLin',
    Matrix.det_transpose]
  exact congrArg (fun x:ℂ=>x*actualPortBerezinLight432
    (actualPortGrassGaussian432 (actualPortAuxBlockKernel432 A B)*O))
    (actualPortAuxBlockBasisDet432 S)


end

open scoped Matrix Kronecker
noncomputable section
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]

theorem actualPortAuxPhysicalColorBlock432
    (U:RLink N YM.CF.SU.E)(cut:Site N)(v:Site N→Vect)
    (h:Safe (frame YM.CF.SU.matter U cut).H)
    (O:actualPortGrass432 (Tx N (Fin 3)⊕Tx N (Fin 3))):
    let S:=(actualPortColorChange432 N actualPortMajoranaColorUnit432).val
    let A:=spin N (Fin 3) actualPortTargetChargeLight432
    let B:=A*(frame actualPortRealColorHom432 U cut).overlap
    let A0:=actualIndexReindex432 (actualPortMatterFieldEquiv432 N)
      (Cfield v * spin N YM.CF.SU.Slot grading)
    let B0:=actualIndexReindex432 (actualPortMatterFieldEquiv432 N)
      (Cfield v * spin N YM.CF.SU.Slot grading * (frame YM.CF.SU.matter U cut).overlap)
    actualPortBerezinLight432
      (actualPortGrassGaussian432 (actualPortAuxBlockKernel432 A0 B0)*
        ExteriorAlgebra.map ((actualPortAuxBlockBasis432 S)ᵀ).toLin' O)=
      actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortAuxBlockKernel432 A B)*O):=by
  dsimp only
  have hA := actualPortFullChiralCongruence432 N v
  have hB := actualPortNativeTargetQuadratic432 U cut v h
  have hS: (actualPortColorChange432 N actualPortMajoranaColorUnit432).val=
      actualPortMajoranaFieldRaw432 N:=rfl
  rw [←hS] at hA
  rw [←hA,←hB]
  have he:=actualPortAuxBlockBerezin432
    (actualPortColorChange432 N actualPortMajoranaColorUnit432).val
    (spin N (Fin 3) actualPortTargetChargeLight432)
    (spin N (Fin 3) actualPortTargetChargeLight432*(frame actualPortRealColorHom432 U cut).overlap) O
  let S:Op (Tx N (Fin 3)):=(actualPortColorChange432 N actualPortMajoranaColorUnit432).val
  let d0:DecidableEq (Tx N (Fin 3)):=inferInstance
  let d1:DecidableEq (Tx N (Fin 3)):=LinearOrder.toDecidableEq
  have hdEq: @Matrix.det (Tx N (Fin 3)) d1 _ ℂ _ S=
      @Matrix.det (Tx N (Fin 3)) d0 _ ℂ _ S:=
    congrArg (fun d:DecidableEq (Tx N (Fin 3))=>@Matrix.det (Tx N (Fin 3)) d _ ℂ _ S)
      (Subsingleton.elim d1 d0)
  have hd1:@Matrix.det (Tx N (Fin 3)) d1 _ ℂ _ S=1:=
    hdEq.trans (actualPortFullMajoranaBasisDet432 N)
  rw [hd1,one_mul,one_mul] at he
  convert he using 1 <;> try congr 1 <;> try exact Subsingleton.elim _ _

end
end Paper
#print axioms Paper.actualPortAuxBlockCongruence432
#print axioms Paper.actualPortAuxBlockBasisDet432
#print axioms Paper.actualPortAuxBlockBerezin432
#print axioms Paper.actualPortAuxPhysicalColorBlock432
