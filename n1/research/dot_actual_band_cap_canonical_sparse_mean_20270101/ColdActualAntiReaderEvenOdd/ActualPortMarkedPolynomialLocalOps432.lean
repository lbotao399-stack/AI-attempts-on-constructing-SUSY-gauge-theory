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

theorem actualPortNativeReaderAlgAntiForm432(s:Finset n)(J A:Op n)(hSupport:∀i r,r∉s→J i r=0)
    (hJ:cc J=J):
    cc (actualPortNativeReaderAlg432 s J hSupport (actualPortGrassForm432 A))=
      (1/2:ℂ) • ∑i,∑j,star (A i j) •
        (actualPortNativeFourierOp432 s J i*actualPortNativeFourierOp432 s J j):=by
  unfold actualPortGrassForm432
  simp only [map_smul,map_sum,map_mul,cc_smul,actualPortCCSum432,cc_mul,
    actualPortNativeReaderAlgAntiGen432 s J hSupport hJ]
  norm_num

theorem actualPortNativeReaderAlgAntiContact432(s:Finset n)(J A:Op n)(hSupport:∀i r,r∉s→J i r=0)
    (hJ:cc J=J):
    cc (actualPortNativeReaderAlg432 s J hSupport ((2:ℂ) • actualPortGrassForm432 A-6•1))=
      (∑i,∑j,star (A i j) •
        (actualPortNativeFourierOp432 s J i*actualPortNativeFourierOp432 s J j))-6•1:=by
  rw [map_sub,map_smul,map_nsmul,map_one,cc_sub,cc_smul,actualPortNativeReaderAlgAntiForm432 s J A hSupport hJ]
  simp [smul_smul,cc_one]
  norm_num [cc]

end
end Paper
#print axioms Paper.actualPortNativeReaderAlgAntiGen432
#print axioms Paper.actualPortNativeReaderAlgAntiForm432
#print axioms Paper.actualPortNativeReaderAlgAntiContact432
