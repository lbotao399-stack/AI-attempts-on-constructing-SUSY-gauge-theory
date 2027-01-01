import ActualPortAuxGeneralLinearInside432
import ActualPortAuxGeneralQuadraticInside432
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

theorem actualPortAuxGeneralLocalReplace432(B:Op (AuxTx432 N))
    (hparts:actualPortAuxIBPNativeCore432 (actualPortAuxPhysicalCharge432 N) B)
    (x:Site N)(D:ActualPortLocalPolyCoeff432)(L R:AuxG432 N)
    (hL:L∈actualPortAuxAwaySpanNative432 x)(hR:R∈actualPortAuxAwaySpanNative432 x):
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B (L*actualPortAuxGeneralRawLocal432 x D*R)=
      actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B (L*actualPortAuxGeneralCorrectedLocal432 x D*R):=by
  apply actualPortAuxSpanReplaceNative432 x _ _ _ _ _ L R hL hR
  intro l r h
  unfold actualPortAuxGeneralRawLocal432 actualPortAuxGeneralCorrectedLocal432
  rw [mul_add,add_mul,actualPortAuxEvalAddNativeCore432,mul_add,add_mul,actualPortAuxEvalAddNativeCore432,
    actualPortAuxGeneralLinearInside432 B hparts x D l r h,actualPortAuxGeneralQuadraticInside432 B hparts x D l r h]

end
end Paper
#print axioms Paper.actualPortAuxGeneralLocalReplace432
