import ActualPortMarkedPolynomialSpan432
import ActualPortAuxBlockGaussianProduct432
import ActualPortHeatPackedKernelAffine432
/-! Exact literal original native projection kernel is affine in the
occupied P variable, with base C(1-B) and J P.  The same PRE sigma
embedding is retained. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 850000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
theorem actualPortHeatPackedProjectionAffine432(s:Finset n)(J P:Op n)(O:actualPortGrass432 n):
    let B:=cutM sᶜ
    let C:=J*(B-(1-B))
    actualPortMarkedNativeFiberPoly432 s J P
      (ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=n)) O)=
      actualPortBerezinLight432 (actualPortGrassGaussian432
        (fromBlocks (-C) C C (C*(1-B)+J*P-C))*actualPortAuxFirstAlg432 O):=by
  intro B C
  let G:=B-(1-B)
  let D:=B*P+(1-B)*(1-P)
  have hk:actualPortMarkedNativeKernel432 J G D=
      fromBlocks (-C) C C (C*(1-B)+J*P-C):=
    actualPortHeatPackedKernelAffine432 s J P
  change actualPortBerezinLight432
    (actualPortGrassGaussian432 (actualPortMarkedNativeKernel432 J G D)*
      actualPortAuxFirstAlg432 O)=_
  rw [hk]

end
end Paper
#print axioms Paper.actualPortHeatPackedProjectionAffine432
