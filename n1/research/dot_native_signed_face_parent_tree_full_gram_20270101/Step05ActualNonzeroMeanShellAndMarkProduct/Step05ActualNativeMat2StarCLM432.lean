import Step05ActualNativePhysicalFactorDerivative432

/-! Exact fixed matrix map for the original selected connector:
rooted left sample times literal ordered straight line times rooted
right sample inverse. In SU2 the inverse is the isometric real-linear
matrix adjoint. This map is fixed before all lattice periods. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology

def rawTopNativeMat2StarCLM432:Mat2→L[ℝ]Mat2:=
  LinearMap.toContinuousLinearMap {
    toFun:=star
    map_add':=by intro A B;exact star_add A B
    map_smul':=by intro r A; simp }

theorem rawTopNativeMat2StarNorm432:‖rawTopNativeMat2StarCLM432‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro A
  change ‖star A‖≤1*‖A‖
  simp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeMat2StarNorm432
