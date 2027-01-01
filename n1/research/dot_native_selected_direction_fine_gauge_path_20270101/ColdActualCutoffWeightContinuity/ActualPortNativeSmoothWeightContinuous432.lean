import ActualPaperCutoffOriginalSmoothComponents432
import ActualPortSU2TopologicalEquiv432
import Mathlib.Topology.Algebra.InfiniteSum.Basic
/-! True fixed native smooth cutoff Wilson weight is globally continuous
on the original finite compact gauge configuration space. -/
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open YM.CF.SU Matrix Finset
open scoped Classical BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 500000
theorem actualPortNativeFaceCutoffContinuous432 {n:Side}(r:ℝ)(p:Cell n):
    Continuous (fun U:Config SU.group n=>actualPaperNativeFaceCutoff432 r U p):=by
  unfold actualPaperNativeFaceCutoff432 actualPaperSmoothRadiusCutoff432
  simp only [actualPortSU2MatrixValue432]
  apply (actualPaperSmoothRadiusDiff432 r).continuous.comp
  apply Complex.continuous_re.comp
  unfold Matrix.trace
  apply continuous_finsetSum
  intro i hi
  exact (SU.group.continuous_mat.comp (by unfold faceValue;fun_prop)).matrix_elem _ _
theorem actualPortNativeSmoothWeightContinuous432 (n:Side)(β r:ℝ):
    Continuous (fun U:Config SU.group n=>(bare β U*∏p:Cell n,actualPaperNativeFaceCutoff432 r U p:ℝ)):=by
  apply (bare_cont β).mul
  apply continuous_finsetProd
  intro p hp
  exact actualPortNativeFaceCutoffContinuous432 r p
end
end Paper
#print axioms Paper.actualPortNativeFaceCutoffContinuous432
#print axioms Paper.actualPortNativeSmoothWeightContinuous432
