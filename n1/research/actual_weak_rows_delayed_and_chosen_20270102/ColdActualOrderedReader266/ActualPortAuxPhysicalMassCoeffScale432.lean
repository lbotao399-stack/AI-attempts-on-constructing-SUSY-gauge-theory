import ActualPortAuxGeneralConstantOrdinary432
import ActualPortScaleGrassGeneric432
/-! Exact inverse physical source scaling for the actual generalized
ordinary contact. Linear, quadratic and constant coefficients are
changed together, including the literal local C(q,p) contact. This
is the same source roster, not an independent fit. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix Finset
noncomputable section
set_option maxHeartbeats 850000
variable {N:Side}[LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]
def actualPortGeneralContactScalar432(x:Site N)(D:ActualPortLocalPolyCoeff432):ℂ:=
  ∑p,∑q,D.quadratic p q*actualPortAuxPhysicalCharge432 N (x,q.1,q.2) (x,p.1,p.2)
def actualPortGeneralScaledPolyCoeff432(b:ℂ)(D:ActualPortLocalPolyCoeff432):ActualPortLocalPolyCoeff432:=
  ⟨fun p=>b*D.linear p,fun p q=>b^2*D.quadratic p q⟩
def actualPortGeneralScaledConstCoeff432(b:ℂ)(x:Site N)(D:ActualPortLocalConstCoeff432):ActualPortLocalConstCoeff432:=
  (D.1+(1-b^2)*actualPortGeneralContactScalar432 x D.2,actualPortGeneralScaledPolyCoeff432 b D.2)

theorem actualPortGeneralConstOrdinarySplit432(x:Site N)(D:ActualPortLocalConstCoeff432):
    actualPortGeneralConstOrdinary432 x D=
      (D.1+actualPortGeneralContactScalar432 x D.2) • 1+actualPortGeneralPreSigmaLocal432 x D.2:=by
  unfold actualPortGeneralConstOrdinary432 actualPortGeneralOrdinaryLocal432
    actualPortGeneralContactScalar432 actualPortGeneralPreSigmaLocal432
  simp only [smul_add,Finset.sum_add_distrib,smul_smul,←Finset.sum_smul,add_smul]
  abel

theorem actualPortGeneralContactScale432(b:ℂ)(x:Site N)(D:ActualPortLocalPolyCoeff432):
    actualPortGeneralContactScalar432 x (actualPortGeneralScaledPolyCoeff432 b D)=
      b^2*actualPortGeneralContactScalar432 x D:=by
  unfold actualPortGeneralContactScalar432 actualPortGeneralScaledPolyCoeff432
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  ring

theorem actualPortGeneralPreScale432(b:ℂ)(x:Site N)(D:ActualPortLocalPolyCoeff432):
    ExteriorAlgebra.map (b • (1:Op (AuxTx432 N))).toLin' (actualPortGeneralPreSigmaLocal432 x D)=
      actualPortGeneralPreSigmaLocal432 x (actualPortGeneralScaledPolyCoeff432 b D):=by
  have hgen(i:AuxTx432 N):ExteriorAlgebra.map (b • (1:Op (AuxTx432 N)).toLin')
      (actualPortGrassGen432 i)=b • actualPortGrassGen432 i:=by
    unfold actualPortGrassGen432
    rw [ExteriorAlgebra.map_apply_ι,Matrix.toLin'_one]
    simp
  unfold actualPortGeneralPreSigmaLocal432 actualPortGeneralScaledPolyCoeff432
  simp only [map_add,map_sum,map_smul,map_mul,hgen,smul_mul_smul_comm,smul_smul]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    rw [mul_comm]
  · apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    congr 1
    ring

theorem actualPortGeneralConstOrdinaryScale432(b:ℂ)(x:Site N)(D:ActualPortLocalConstCoeff432):
    ExteriorAlgebra.map (b • (1:Op (AuxTx432 N))).toLin' (actualPortGeneralConstOrdinary432 x D)=
      actualPortGeneralConstOrdinary432 x (actualPortGeneralScaledConstCoeff432 b x D):=by
  rw [actualPortGeneralConstOrdinarySplit432,actualPortGeneralConstOrdinarySplit432,
    map_add,map_smul,map_one,actualPortGeneralPreScale432]
  unfold actualPortGeneralScaledConstCoeff432
  rw [actualPortGeneralContactScale432]
  congr 2
  ring

theorem actualPortGeneralConstOrdinaryWordScale432(b:ℂ)(w:List (Site N×ActualPortLocalConstCoeff432)):
    ExteriorAlgebra.map (b • (1:Op (AuxTx432 N))).toLin'
      ((w.map fun e=>actualPortGeneralConstOrdinary432 e.1 e.2).prod)=
      ((w.map fun e=>actualPortGeneralConstOrdinary432 e.1
        (actualPortGeneralScaledConstCoeff432 b e.1 e.2)).prod):=by
  induction w with
  | nil=>simp
  | cons e w ih=>
    simp only [List.map_cons,List.prod_cons]
    rw [map_mul,actualPortGeneralConstOrdinaryScale432 b e.1 e.2,ih]
end
end Paper
#print axioms Paper.actualPortGeneralConstOrdinarySplit432
#print axioms Paper.actualPortGeneralContactScale432
#print axioms Paper.actualPortGeneralConstOrdinaryScale432
#print axioms Paper.actualPortGeneralConstOrdinaryWordScale432
