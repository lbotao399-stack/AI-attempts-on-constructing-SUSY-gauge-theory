import ActualPortMarkedPolynomialCAR432
/-! Explicit native CAR images of the elementary generator, linear form,
and quadratic form with the contact constant retained. Useful to identify
physical local source matrices after their exact basis transport. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 700000

theorem actualPortNativeReaderAlgAntiGen432(s:Finset n)(J:Op n)(hSupport:∀i r,r∉s→J i r=0)
    (hJ:cc J=J)(i:n):
    cc (actualPortNativeReaderAlg432 s J hSupport (actualPortGrassGen432 i))=
      actualPortNativeFourierOp432 s J i:=by
  unfold actualPortGrassGen432
  rw [actualPortNativeReaderAlgAntiIota432 s J hSupport hJ]
  unfold actualPortNativeReaderAnti432
  simp [Pi.single_apply,ite_smul]

end
end Paper
#print axioms Paper.actualPortNativeReaderAlgAntiGen432
