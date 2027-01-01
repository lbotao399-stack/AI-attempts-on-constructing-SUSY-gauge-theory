import ActualPortSeamGaussian432
import ActualPortOriginalAuxPhysicalPolynomial432
/-! Same raw physical doubled auxiliary Gaussian across any literal
target AP cut. Arbitrary sigma polynomial is transported by the same
site-sign involution on both blocks; the exact determinant is 1.
This does not substitute a forward plaquette for a reflected signed one. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 900000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]

theorem actualPortAuxPhysicalSeamSigma432(d:Site N)
    {K:Type*}[Group K](R:K→*UNI (Fin 3))(U:RLink N K)(C:Op SpinIdx)
    (h:Safe (frame R U (anticut N)).H)(O:actualPortGrass432 (Tx N (Fin 3))):
    let S:=(actualPortSeamUnitary432 N (Fin 3) d).val
    let A:=spin N (Fin 3) C
    actualPortBerezinLight432
      (actualPortGrassGaussian432 (actualPortAuxBlockKernel432 A (A*(frame R U d).overlap))*
        ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Tx N (Fin 3)))
          (ExteriorAlgebra.map (Sᵀ).toLin' O))=
      actualPortBerezinLight432
        (actualPortGrassGaussian432 (actualPortAuxBlockKernel432 A (A*(frame R U (anticut N)).overlap))*
          ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Tx N (Fin 3))) O):=by
  intro S A
  have hA:Sᵀ*A*S=A:=by
    have hs:=actualPortSeamSpin432 (n:=Fin 3) d C
    rw [twist_formula,actualPortSeamUnitaryStar432] at hs
    rw [show Sᵀ=S from actualPortSeamUnitaryTranspose432 d]
    exact hs
  have hB:Sᵀ*(A*(frame R U (anticut N)).overlap)*S=A*(frame R U d).overlap:=
    actualPortSeamChargedQuadratic432 d R U C h
  have he:=actualPortAuxBlockBerezin432 S A (A*(frame R U (anticut N)).overlap)
    (ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Tx N (Fin 3))) O)
  rw [hA,hB,actualPortAuxBlockSigmaEmb432] at he
  let d0:DecidableEq (Tx N (Fin 3)):=inferInstance
  let d1:DecidableEq (Tx N (Fin 3)):=LinearOrder.toDecidableEq
  have hdEq:@Matrix.det (Tx N (Fin 3)) d1 _ ℂ _ S=@Matrix.det (Tx N (Fin 3)) d0 _ ℂ _ S:=
    congrArg (fun d:DecidableEq (Tx N (Fin 3))=>@Matrix.det (Tx N (Fin 3)) d _ ℂ _ S) (Subsingleton.elim d1 d0)
  have hd1:@Matrix.det (Tx N (Fin 3)) d1 _ ℂ _ S=1:=hdEq.trans (actualPortSeamDet432 d)
  rw [hd1,one_mul,one_mul] at he
  convert he using 1 <;> try congr 1 <;> try exact Subsingleton.elim _ _
end
end Paper
#print axioms Paper.actualPortAuxPhysicalSeamSigma432
