import XuGap.ClusterFunctional

/-!
# One bounded operator for all matrix element limits
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {I : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter I) {C : ℝ} (T : I → H →L[ℂ] H)
    (h : ∀ i, ‖T i‖ ≤ C)
variable (hC : 0 ≤ C)
variable [CompleteSpace H]

theorem clusterVector_add (x y : H) :
    clusterVector U T h (x+y) = clusterVector U T h x + clusterVector U T h y := by
  apply ext_inner_right ℂ
  intro z
  rw [inner_add_left,clusterVector_test,clusterVector_test,clusterVector_test]
  apply tendsto_nhds_unique (cluster_read U T h (x+y) z)
  simpa only [map_add,inner_add_left] using
    (cluster_read U T h x z).add (cluster_read U T h y z)

theorem clusterVector_smul (x : H) (c : ℂ) :
    clusterVector U T h (c • x) = c • clusterVector U T h x := by
  apply ext_inner_right ℂ
  intro y
  rw [inner_smul_left,clusterVector_test,clusterVector_test]
  apply tendsto_nhds_unique (cluster_read U T h (c • x) y)
  simpa only [map_smul,inner_smul_left] using (cluster_read U T h x y).const_mul (conj c)

def clusterOperator : H →L[ℂ] H :=
  LinearMap.mkContinuous
    ({ toFun := clusterVector U T h
       map_add' := clusterVector_add U T h
       map_smul' := fun c x => clusterVector_smul U T h x c } : H →ₗ[ℂ] H)
    C (clusterVector_bound U T h hC)

theorem clusterOperator_bound : ‖clusterOperator U T h hC‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (clusterVector_bound U T h hC)

theorem clusterOperator_matrix (x y : H) :
    Tendsto (fun i => ⟪T i x,y⟫_ℂ) (U : Filter I)
      (𝓝 ⟪clusterOperator U T h hC x,y⟫_ℂ) := by
  change Tendsto _ _ (𝓝 ⟪clusterVector U T h x,y⟫_ℂ)
  rw [clusterVector_test]
  exact cluster_read U T h x y

theorem clusterOperator_sandwich (P Q : H →L[ℂ] H) (x y : H) :
    Tendsto (fun i => ⟪(P * T i * Q) x,y⟫_ℂ) (U : Filter I)
      (𝓝 ⟪(P * clusterOperator U T h hC * Q) x,y⟫_ℂ) := by
  simpa only [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.mul_apply] using
    clusterOperator_matrix U T h hC (Q x) (ContinuousLinearMap.adjoint P y)

theorem clusterOperator_exact {P Q A : H →L[ℂ] H}
    (e : ∀ᶠ i in (U : Filter I), P * T i * Q = A) :
    P * clusterOperator U T h hC * Q = A := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  apply tendsto_nhds_unique (clusterOperator_sandwich U T h hC P Q x y)
  exact tendsto_const_nhds.congr' (e.mono (fun i hi => congrArg (fun L : H →L[ℂ] H => ⟪L x,y⟫_ℂ) hi.symm))

#print axioms XuGap.clusterVector_add
#print axioms XuGap.clusterVector_smul
#print axioms XuGap.clusterOperator_bound
#print axioms XuGap.clusterOperator_matrix
#print axioms XuGap.clusterOperator_sandwich
#print axioms XuGap.clusterOperator_exact

end XuGap
