import ActualPortAuxPhysicalMarkedWord432
/-! General local linear/quadratic sigma field coefficients, as needed
for the explicit reflected source. The exact physical charge contact is
C_{qp} for every quadratic coefficient, not an assumed repeated -6.
One common auxiliary Gaussian and separated sites only. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 400000
variable {N:Side}[LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]

abbrev ActualPortLocalIndex432:=SpinIdx×Fin 3
structure ActualPortLocalPolyCoeff432 where
  linear:ActualPortLocalIndex432→ℂ
  quadratic:ActualPortLocalIndex432→ActualPortLocalIndex432→ℂ

def actualPortAuxGeneralRawLocal432(x:Site N)(D:ActualPortLocalPolyCoeff432):AuxG432 N:=
  (∑p, D.linear p • actualPortAuxSigmaNativeCore432 (x,p.1,p.2))+
    ∑p,∑q,D.quadratic p q • (actualPortAuxSigmaNativeCore432 (x,p.1,p.2)*actualPortAuxSigmaNativeCore432 (x,q.1,q.2))

def actualPortAuxGeneralCorrectedLocal432(x:Site N)(D:ActualPortLocalPolyCoeff432):AuxG432 N:=
  (∑p, D.linear p • actualPortGrassGen432 (Sum.inr (x,p.1,p.2)))+
    ∑p,∑q,D.quadratic p q •
      (actualPortGrassGen432 (Sum.inr (x,p.1,p.2))*actualPortGrassGen432 (Sum.inr (x,q.1,q.2))+
        (actualPortAuxPhysicalCharge432 N (x,q.1,q.2) (x,p.1,p.2)) • 1)

theorem actualPortAuxGeneralPairLocalNative432(B:Op (AuxTx432 N))
    (hparts:actualPortAuxIBPNativeCore432 (actualPortAuxPhysicalCharge432 N) B)(x:Site N)
    (p q:ActualPortLocalIndex432)(l r:List (AuxTx432 N⊕AuxTx432 N))(h:actualPortAuxAvoidSite432 x (l++r)):
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B
      (actualPortAuxWord432 l*(actualPortAuxSigmaNativeCore432 (x,p.1,p.2)*actualPortAuxSigmaNativeCore432 (x,q.1,q.2))*actualPortAuxWord432 r)=
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B
      (actualPortAuxWord432 l*(actualPortGrassGen432 (Sum.inr (x,p.1,p.2))*actualPortGrassGen432 (Sum.inr (x,q.1,q.2))+
        (actualPortAuxPhysicalCharge432 N (x,q.1,q.2) (x,p.1,p.2)) • 1)*actualPortAuxWord432 r):=by
  rw [actualPortAuxSigmaPairInsideNativeCore432 _ _ (actualPortAuxPhysicalSkew432 N) (by
      ext i j
      have ht:=congrFun (congrFun (actualPortAuxPhysicalSquare432 N) i) j
      by_cases hij:i=j
      · subst j; simpa only [Matrix.neg_apply,Matrix.one_apply,if_pos rfl] using ht
      · simpa only [Matrix.neg_apply,Matrix.one_apply,if_neg hij] using ht)
    hparts _ _ l r (actualPortAuxPhysicalRow432 x l r h _ rfl) (actualPortAuxPhysicalRow432 x l r h _ rfl)]
  rw [mul_add,add_mul,actualPortAuxEvalAddNativeCore432,mul_smul_comm,smul_mul_assoc,mul_one,
    actualPortAuxEvalSmulNativeCore432,←actualPortAuxWordAppend432]


end
end Paper
#print axioms Paper.actualPortAuxGeneralPairLocalNative432
