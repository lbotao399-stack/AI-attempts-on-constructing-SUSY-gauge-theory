import ActualPortAuxFullShear432
import ActualPortAuxBlockGaussianProduct432
/-! Exact scalar and block-kernel congruence, kept independent of the
large dependent physical source and ordered-cut elaboration. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 400000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
theorem actualPortPackedScalarKernelCong432(C0 C X Y A:Op n)(w v:ℝ)
    (hC:C0=C)(hA:C*X+Y=A)(hw:w=v)(O:actualPortGrass432 n):
    (w:ℂ)*actualPortBerezinLight432 (actualPortGrassGaussian432
      (actualPortAuxPreKernel432 C0 (C0*X+Y))*actualPortAuxFirstAlg432 O)=
    (v:ℂ)*actualPortBerezinLight432 (actualPortGrassGaussian432
      (actualPortAuxPreKernel432 C A)*actualPortAuxFirstAlg432 O):=by rw [hC,hA,hw]
theorem actualPortPackedScalarAssoc432(a w:ℝ)(z:ℂ):
    (((a*w:ℝ):ℂ)*z)=(a:ℂ)*((w:ℂ)*z):=by push_cast;ring
end
end Paper
#print axioms Paper.actualPortPackedScalarKernelCong432
#print axioms Paper.actualPortPackedScalarAssoc432
