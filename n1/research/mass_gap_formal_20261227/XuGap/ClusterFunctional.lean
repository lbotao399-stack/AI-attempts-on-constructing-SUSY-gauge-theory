import XuGap.OperatorCluster

/-!
# The weak cluster value in one column
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {I : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter I) {C : ℝ} (T : I → H →L[ℂ] H)
    (h : ∀ i, ‖T i‖ ≤ C)
variable (hC : 0 ≤ C)

include h in
def clusterFunctional (x : H) : H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := clusterRead U T x
       map_add' := by
         intro y z
         apply tendsto_nhds_unique (cluster_read U T h x (y+z))
         simpa only [inner_add_right] using
           (cluster_read U T h x y).add (cluster_read U T h x z)
       map_smul' := by
         intro c y
         apply tendsto_nhds_unique (cluster_read U T h x (c • y))
         simpa only [inner_smul_right,RingHom.id_apply,smul_eq_mul] using
           (cluster_read U T h x y).const_mul c } : H →ₗ[ℂ] ℂ)
    (C*‖x‖) (cluster_cost U T h x)

include hC in
theorem clusterFunctional_bound (x : H) : ‖clusterFunctional U T h x‖ ≤ C * ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _))
    (cluster_cost U T h x)

variable [CompleteSpace H]

def clusterVector (x : H) := (InnerProductSpace.toDual ℂ H).symm (clusterFunctional U T h x)

theorem clusterVector_test (x y : H) : ⟪clusterVector U T h x,y⟫_ℂ = clusterRead U T x y :=
  InnerProductSpace.toDual_symm_apply

include hC in
theorem clusterVector_bound (x : H) : ‖clusterVector U T h x‖ ≤ C * ‖x‖ := by
  rw [clusterVector,LinearIsometryEquiv.norm_map]
  exact clusterFunctional_bound U T h hC x

#print axioms XuGap.clusterFunctional_bound
#print axioms XuGap.clusterVector_test
#print axioms XuGap.clusterVector_bound

end XuGap
