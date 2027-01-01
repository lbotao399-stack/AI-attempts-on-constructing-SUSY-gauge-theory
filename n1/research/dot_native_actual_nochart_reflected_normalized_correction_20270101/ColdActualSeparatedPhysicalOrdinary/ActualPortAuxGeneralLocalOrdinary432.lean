import ActualPortAuxGeneralLocalContact432
import ActualPortPhysicalPreSigmaWord432
import ActualPortAuxBlockSecondIntegral432
/-! Actual common physical auxiliary Gaussian converted to ordinary
lambda with the exact generalized local charge contact, for any finite
roster of separated linear/quadratic physical source coefficients.
The native Gaussian integration-by-parts is discharged by its actual
proved physical charge identity; rho is a single fixed nonzero
reference orientation, not a sample-dependent factor. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1200000
variable {N:Side}[LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]

def actualPortGeneralPreSigmaLocal432(x:Site N)(D:ActualPortLocalPolyCoeff432):actualPortGrass432 (AuxTx432 N):=
  (∑p,D.linear p • actualPortGrassGen432 (x,p.1,p.2))+
    ∑p,∑q,D.quadratic p q • (actualPortGrassGen432 (x,p.1,p.2)*actualPortGrassGen432 (x,q.1,q.2))

def actualPortGeneralOrdinaryLocal432(x:Site N)(D:ActualPortLocalPolyCoeff432):actualPortGrass432 (AuxTx432 N):=
  (∑p,D.linear p • actualPortGrassGen432 (x,p.1,p.2))+
    ∑p,∑q,D.quadratic p q • (actualPortGrassGen432 (x,p.1,p.2)*actualPortGrassGen432 (x,q.1,q.2)+
      (actualPortAuxPhysicalCharge432 N (x,q.1,q.2) (x,p.1,p.2)) • 1)

theorem actualPortGeneralPreShearLocal432(x:Site N)(D:ActualPortLocalPolyCoeff432):
    actualPortAuxFullShearAlg432 (ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=AuxTx432 N))
      (actualPortGeneralPreSigmaLocal432 x D))=actualPortAuxGeneralRawLocal432 x D:=by
  simp only [actualPortGeneralPreSigmaLocal432,actualPortAuxGeneralRawLocal432,map_add,map_sum,map_smul,map_mul,
    actualPortPhysicalPreSigmaGen432,actualPortAuxFullShearGen432]

theorem actualPortGeneralOrdinaryLambdaLocal432(x:Site N)(D:ActualPortLocalPolyCoeff432):
    ExteriorAlgebra.map (actualPortLambdaLinear432 (n:=AuxTx432 N)) (actualPortGeneralOrdinaryLocal432 x D)=
      actualPortAuxGeneralCorrectedLocal432 x D:=by
  simp only [actualPortGeneralOrdinaryLocal432,actualPortAuxGeneralCorrectedLocal432,map_add,map_sum,map_smul,map_mul,
    actualPortLambdaMapGen432,map_one]

theorem actualPortGeneralPreShearWord432(w:List (Site N×ActualPortLocalPolyCoeff432)):
    actualPortAuxFullShearAlg432 (ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=AuxTx432 N))
      ((w.map fun e=>actualPortGeneralPreSigmaLocal432 e.1 e.2).prod))=
      (w.map fun e=>actualPortAuxGeneralRawLocal432 e.1 e.2).prod:=by
  induction w with
  | nil=>simp
  | cons a w ih=>simp only [List.map_cons,List.prod_cons,map_mul,actualPortGeneralPreShearLocal432,ih]

theorem actualPortGeneralOrdinaryLambdaWord432(w:List (Site N×ActualPortLocalPolyCoeff432)):
    ExteriorAlgebra.map (actualPortLambdaLinear432 (n:=AuxTx432 N))
      ((w.map fun e=>actualPortGeneralOrdinaryLocal432 e.1 e.2).prod)=
      (w.map fun e=>actualPortAuxGeneralCorrectedLocal432 e.1 e.2).prod:=by
  induction w with
  | nil=>simp
  | cons a w ih=>simp only [List.map_cons,List.prod_cons,map_mul,actualPortGeneralOrdinaryLambdaLocal432,ih]

theorem actualPortGeneralPhysicalOrdinarySeparated432:
    ∃ρ:ℂ,ρ≠0 ∧ ∀ (B:Op (AuxTx432 N))(w:List (Site N×ActualPortLocalPolyCoeff432)),(w.map Prod.fst).Nodup→
      actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortAuxPreKernel432 (actualPortAuxPhysicalCharge432 N) B)*
        ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=AuxTx432 N))
          ((w.map fun e=>actualPortGeneralPreSigmaLocal432 e.1 e.2).prod))=
      ρ*actualPortBerezinLight432 (actualPortGrassGaussian432 B*
          ((w.map fun e=>actualPortGeneralOrdinaryLocal432 e.1 e.2).prod)):=by
  refine ⟨actualPortAuxBzPair432 (actualPortAuxTop432 (n:=AuxTx432 N)) actualPortAuxTop432 *
    actualPortBerezinLight432 (actualPortGrassGaussian432 (-actualPortAuxPhysicalCharge432 N)),
    mul_ne_zero actualPortAuxBzBlockTopNonzero432 actualPortAuxNegativePhysicalReference432,?_⟩
  intro B w hw
  rw [actualPortAuxFullShearIntegral432,actualPortGeneralPreShearWord432,
    actualPortAuxGeneralWholeSeparated432 B (actualPortAuxPhysicalIBPComplete432 B) w hw,←actualPortGeneralOrdinaryLambdaWord432]
  unfold actualPortAuxEvalNativeCore432
  rw [←actualPortAuxBlockSecondLinLiteral432]
  change actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks (-actualPortAuxPhysicalCharge432 N) 0 0 B)*
    actualPortAuxSecondAlg432 ((w.map fun e=>actualPortGeneralOrdinaryLocal432 e.1 e.2).prod))=_
  exact actualPortAuxBlockSecondIntegral432 _ _ _
end
end Paper
#print axioms Paper.actualPortGeneralPreShearLocal432
#print axioms Paper.actualPortGeneralOrdinaryLambdaLocal432
#print axioms Paper.actualPortGeneralPreShearWord432
#print axioms Paper.actualPortGeneralOrdinaryLambdaWord432
#print axioms Paper.actualPortGeneralPhysicalOrdinarySeparated432
