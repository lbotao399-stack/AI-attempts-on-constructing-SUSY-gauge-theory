import YM.CF.Fock.Semig
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
/-! Actual original native Fock heat quantization, using the original
dg_exp/ferment theorem and literal spectral grow.  This binds
the physical packed quadratic heat exponential to the same CFC
one-particle operator used in the thermal pair-wave source. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 900000
variable {n:Type*}[Fintype n][LinearOrder n][Nonempty n]
theorem actualPortNativeDgLiteral432(H:Op n):
    dg H=∑i,∑j,H i j • (put i*takeF j):=rfl

theorem actualPortNativeGrowCFC432(H:Op n)(hH:IsSelfAdjoint H)(u:ℝ):
    grow H u=cfc (fun x:ℝ=>Real.exp (u*x)) H:=by
  let h:Matrix.IsHermitian H:=Matrix.isHermitian_iff_isSelfAdjoint.mpr hH
  let U:=h.eigenvectorUnitary
  let d:=h.eigenvalues
  have hh:H=spectral U d:=h.spectral_theorem
  have hg:grow H u=spectral U (fun i=>Real.exp (u*d i)):=by
    rw [hh,glacial]
  rw [hg,h.cfc_eq,Matrix.IsHermitian.cfc]
  rfl

theorem actualPortNativeFockThermal432(H:Op n)(hH:IsSelfAdjoint H)(u:ℝ):
    exp (u • dg H)=quant (cfc (fun x:ℝ=>Real.exp (u*x)) H):=by
  rw [←ferment hH u,actualPortNativeGrowCFC432 H hH u]
end
end Paper
#print axioms Paper.actualPortNativeDgLiteral432
#print axioms Paper.actualPortNativeGrowCFC432
#print axioms Paper.actualPortNativeFockThermal432
