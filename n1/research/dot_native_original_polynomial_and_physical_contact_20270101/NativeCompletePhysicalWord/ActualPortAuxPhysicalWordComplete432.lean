import ActualPortAuxFullShear432
import ActualPortAuxNativeGaussianIBP432

/-! Complete native physical separated marked word contact proof.
The former Gaussian-parts hypothesis is discharged by the strict
actual right-contraction Gaussian theorem, on the same charge,
operator and ordered local fields. No gauge-law input is needed
for this finite exterior statement. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 800000
variable {N:Side}[LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]

theorem actualPortAuxPhysicalIBPComplete432 (B:Op (AuxTx432 N)):
    actualPortAuxIBPNativeCore432 (actualPortAuxPhysicalCharge432 N) B:=by
  apply actualPortAuxIBPCompleteNative432
  · exact actualPortAuxPhysicalSkew432 N
  · ext i j
    have h:=congrFun (congrFun (actualPortAuxPhysicalSquare432 N) i) j
    by_cases hij:i=j
    · simpa only [Matrix.neg_apply,Matrix.one_apply,if_pos hij] using h
    · simpa only [Matrix.neg_apply,Matrix.one_apply,if_neg hij] using h

theorem actualPortAuxPhysicalWordComplete432(B:Op (AuxTx432 N))
    (V:TargetNativeGaugeField (N*2))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site N×ActualPortFieldLight432))(h:(w.map Prod.fst).Nodup):
    actualPortBerezinLight432 (actualPortGrassGaussian432
      (actualPortAuxPreKernel432 (actualPortAuxPhysicalCharge432 N) B)*
        actualPortAuxPreWord432 V Z w)=
    actualPortAuxEvalNativeCore432 (actualPortAuxPhysicalCharge432 N) B
      (ExteriorAlgebra.map (actualPortLambdaLinear432 (n:=AuxTx432 N))
        (actualPortTargetWord432 V Z w)):=by
  rw [actualPortAuxFullShearIntegral432,actualPortAuxFullShearWord432]
  exact actualPortAuxSeparatedPhysicalWord432 B (actualPortAuxPhysicalIBPComplete432 B) V Z w h

end
end Paper
#print axioms Paper.actualPortAuxPhysicalIBPComplete432
#print axioms Paper.actualPortAuxPhysicalWordComplete432
