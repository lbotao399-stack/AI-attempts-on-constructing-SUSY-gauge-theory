import ActualNativeHeatArcDerivative
import PauliDirectionNorm

/-! Exact Pauli normalization of the compiled physical mark receiver.
Rescaling the actual single-link real coordinate by r contributes
precisely |r|. The caller can set r=1/2 for the half-Pauli convention,
or its actual single-coordinate chart weight; no assertion for arbitrary
multi-link mixed derivatives is made. -/
set_option autoImplicit false
noncomputable section
namespace Step18Aux.LocalHeat.Arc
open Paper Matrix
open Step18Aux.LocalHeat.Mark
open scoped Matrix.Norms.L2Operator
variable {N:ℕ+}

theorem derivativeFactor_exact (u:ℝ) (a:Fin 3) :
    derivativeFactor u a=16*HMarkConstant*tensorMarkCost u := by
  unfold derivativeFactor
  rw [adjointDirection_norm]
  ring

theorem scaled_actual_native_heat_arc_derivatives (β:ℝ) {c:SU2→ℝ} (hc:IsCutoff c)
    (U:GaugeField (N*2)) (e:Paper.Lattice N×Fin 4) (a:Fin 3) (p:Component N) (hp:p.1=e.1)
    (hU:wilsonWeight β c U≠0) {u:ℝ} (hu:0≤u) (r:ℝ) :
    HasDerivAt (fun t:ℝ=>nativeCreatorPath U e a u (r*t)) (r•_root_.deriv (nativeCreatorPath U e a u) 0) 0 ∧
    HasDerivAt (fun t:ℝ=>nativeRemoverPath U e a u (r*t)) (r•_root_.deriv (nativeRemoverPath U e a u) 0) 0 ∧
    rootCost localRate p (r•_root_.deriv (nativeCreatorPath U e a u) 0)≤
      |r| *(16*HMarkConstant*tensorMarkCost u) ∧
    rootCost localRate p (r•_root_.deriv (nativeRemoverPath U e a u) 0)≤
      |r| *(16*HMarkConstant*tensorMarkCost u) := by
  obtain ⟨hC,hR,bC,bR⟩:=actual_native_heat_arc_derivatives β hc U e a p hp hU hu
  have hr : HasDerivAt (fun t:ℝ=>r*t) r 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_mul r
  have hC' : HasDerivAt (nativeCreatorPath U e a u) (_root_.deriv (nativeCreatorPath U e a u) 0) (r*0) := by simpa using hC
  have hR' : HasDerivAt (nativeRemoverPath U e a u) (_root_.deriv (nativeRemoverPath U e a u) 0) (r*0) := by simpa using hR
  refine ⟨hC'.scomp 0 hr,hR'.scomp 0 hr,?_,?_⟩
  · rw [root_smul,←derivativeFactor_exact u a]
    exact mul_le_mul_of_nonneg_left bC (abs_nonneg r)
  · rw [root_smul,←derivativeFactor_exact u a]
    exact mul_le_mul_of_nonneg_left bR (abs_nonneg r)

#print axioms derivativeFactor_exact
#print axioms scaled_actual_native_heat_arc_derivatives
end Step18Aux.LocalHeat.Arc
