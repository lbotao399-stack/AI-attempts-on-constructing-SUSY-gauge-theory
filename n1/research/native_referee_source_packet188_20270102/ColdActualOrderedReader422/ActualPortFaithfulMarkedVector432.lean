import YM.CF.Fock.Coord
import Mathlib.Analysis.InnerProductSpace.LinearMap
/-! All native FC marks on one fixed unit reference uniquely determine
the same original Fock vector, even at unequal occupied rank.
No division by a marked or unmarked gauge weight. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortFaithfulMarkedVector432(r v w:Wave n)(hr:‖r‖=1)
    (h:∀M:FC n,inner ℂ r (acts M v)=inner ℂ r (acts M w)):v=w:=by
  let L:Wave n→L[ℂ] Wave n:=InnerProductSpace.rankOne ℂ r (v-w)
  let M:FC n:=(Matrix.toEuclideanCLM (n:=Finset n) (𝕜:=ℂ)).symm L
  have hm:acts M=L:=(Matrix.toEuclideanCLM (n:=Finset n) (𝕜:=ℂ)).apply_symm_apply L
  have hzero:inner ℂ r (acts M (v-w))=0:=by rw [map_sub,inner_sub_right,h M,sub_self]
  rw [hm] at hzero
  change inner ℂ r (inner ℂ (v-w) (v-w) • r)=0 at hzero
  rw [inner_smul_right,show inner ℂ r r=1 by rw [inner_self_eq_norm_sq_to_K,hr];norm_num,mul_one] at hzero
  have hz:inner ℂ (v-w) (v-w)=0:=hzero
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
end
end Paper
#print axioms Paper.actualPortFaithfulMarkedVector432
