import ActualPortAuxGeneralLocalContactCore432
/-! General local linear/quadratic sigma field coefficients, as needed
for the explicit reflected source. The exact physical charge contact is
C_{qp} for every quadratic coefficient, not an assumed repeated -6.
One common auxiliary Gaussian and separated sites only. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 600000
variable {N:Side}[LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]

theorem actualPortAuxGeneralLinearInside432(B:Op (AuxTx432 N))
    (hparts:actualPortAuxIBPNativeCore432 (actualPortAuxPhysicalCharge432 N) B)(x:Site N)
    (D:ActualPortLocalPolyCoeff432)(l r:List (AuxTx432 N⊕AuxTx432 N))(h:actualPortAuxAvoidSite432 x (l++r)):
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B
      (actualPortAuxWord432 l*(∑p, D.linear p • actualPortAuxSigmaNativeCore432 (x,p.1,p.2))*actualPortAuxWord432 r)=
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B
      (actualPortAuxWord432 l*(∑p, D.linear p • actualPortGrassGen432 (Sum.inr (x,p.1,p.2)))*actualPortAuxWord432 r):=by
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    actualPortAuxEvalSumNativeCore432,actualPortAuxEvalSmulNativeCore432]
  apply Finset.sum_congr rfl
  intro p hp
  rw [actualPortAuxSigmaInsideNativeCore432 _ _ (actualPortAuxPhysicalSkew432 N) (by
        ext i j
        have ht:=congrFun (congrFun (actualPortAuxPhysicalSquare432 N) i) j
        by_cases hij:i=j
        · subst j; simpa only [Matrix.neg_apply,Matrix.one_apply,if_pos rfl] using ht
        · simpa only [Matrix.neg_apply,Matrix.one_apply,if_neg hij] using ht)
      hparts _ l r (actualPortAuxPhysicalRow432 x l r h _ rfl)]
end
end Paper
#print axioms Paper.actualPortAuxGeneralLinearInside432
