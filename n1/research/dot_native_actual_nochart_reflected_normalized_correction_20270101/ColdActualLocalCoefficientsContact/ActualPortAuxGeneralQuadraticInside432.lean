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

theorem actualPortAuxGeneralQuadraticInside432(B:Op (AuxTx432 N))
    (hparts:actualPortAuxIBPNativeCore432 (actualPortAuxPhysicalCharge432 N) B)(x:Site N)
    (D:ActualPortLocalPolyCoeff432)(l r:List (AuxTx432 N⊕AuxTx432 N))(h:actualPortAuxAvoidSite432 x (l++r)):
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B
      (actualPortAuxWord432 l*(∑p,∑q,D.quadratic p q • (actualPortAuxSigmaNativeCore432 (x,p.1,p.2)*actualPortAuxSigmaNativeCore432 (x,q.1,q.2)))*actualPortAuxWord432 r)=
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B
      (actualPortAuxWord432 l*(∑p,∑q,D.quadratic p q •
        (actualPortGrassGen432 (Sum.inr (x,p.1,p.2))*actualPortGrassGen432 (Sum.inr (x,q.1,q.2))+
          (actualPortAuxPhysicalCharge432 N (x,q.1,q.2) (x,p.1,p.2)) • 1))*actualPortAuxWord432 r):=by
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    actualPortAuxEvalSumNativeCore432,actualPortAuxEvalSmulNativeCore432]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  exact congrArg (fun z=>D.quadratic p q*z) (actualPortAuxGeneralPairLocalNative432 B hparts x p q l r h)
end
end Paper
#print axioms Paper.actualPortAuxGeneralQuadraticInside432
