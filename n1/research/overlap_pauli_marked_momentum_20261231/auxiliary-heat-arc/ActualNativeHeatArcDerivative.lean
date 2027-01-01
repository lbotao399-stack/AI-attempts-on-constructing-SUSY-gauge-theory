import ActualHeatFunctionalSmooth
import ActualMarkedHDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Quantitative derivative in the actual owner Pauli direction at a
nonzero original Wilson-weight field. Independently established
analytic differentiability + the rooted physical finite difference
yield the derivative bound. No derivative of eigenvectors, no
inference "Lipschitz implies differentiable", no arbitrary-field
regularity, and no claim for six mixed marks. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Arc
open Paper Matrix Filter
open Step18Aux.LocalHeat.Mark
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
open scoped Matrix.Norms.L2Operator Topology
variable {N:ℕ+}

def nativeCreatorPath (U:GaugeField (N*2)) (e:Paper.Lattice N×Fin 4) (a:Fin 3) (u:ℝ) (t:ℝ) : FieldOp N :=
  reindexOp N (targetCut N) (linkedCreator (turnFine U e (markArc a t)) u)
def nativeRemoverPath (U:GaugeField (N*2)) (e:Paper.Lattice N×Fin 4) (a:Fin 3) (u:ℝ) (t:ℝ) : FieldOp N :=
  reindexOp N (targetCut N) (linkedRemover (turnFine U e (markArc a t)) u)

theorem nativeCreatorPath_eq (U:GaugeField (N*2)) (e:Paper.Lattice N×Fin 4) (a:Fin 3) (u:ℝ) :
    nativeCreatorPath U e a u=(fun t=>creatorFromH u (fineHPath (targetCut N) U e a t)) := by
  funext t
  unfold nativeCreatorPath fineHPath
  rw [linkedCreator_reindex,creatorFromH_exact]
theorem nativeRemoverPath_eq (U:GaugeField (N*2)) (e:Paper.Lattice N×Fin 4) (a:Fin 3) (u:ℝ) :
    nativeRemoverPath U e a u=(fun t=>removerFromH u (fineHPath (targetCut N) U e a t)) := by
  funext t
  unfold nativeRemoverPath fineHPath
  rw [linkedRemover_reindex,removerFromH_exact]

theorem nativeCreatorPath_zero (U:GaugeField (N*2)) (e:Paper.Lattice N×Fin 4) (a:Fin 3) (u:ℝ) :
    nativeCreatorPath U e a u 0=reindexOp N (targetCut N) (linkedCreator U u) := by
  unfold nativeCreatorPath
  rw [markArc_zero,turnFine_one]
theorem nativeRemoverPath_zero (U:GaugeField (N*2)) (e:Paper.Lattice N×Fin 4) (a:Fin 3) (u:ℝ) :
    nativeRemoverPath U e a u 0=reindexOp N (targetCut N) (linkedRemover U u) := by
  unfold nativeRemoverPath
  rw [markArc_zero,turnFine_one]

theorem nativeCreatorPath_differentiable (β:ℝ) {c:SU2→ℝ} (hc:IsCutoff c)
    (U:GaugeField (N*2)) (e:Paper.Lattice N×Fin 4) (a:Fin 3) (u:ℝ) (hU:wilsonWeight β c U≠0) :
    DifferentiableAt ℝ (nativeCreatorPath U e a u) 0 := by
  have hR := (wilsonFamily N β hc).regular U hU
  have hs : ‖YM.CF.slack (fineHPath (targetCut N) U e a 0)‖<1 := by
    rw [fineHPath_zero]
    exact actual_regular_slack _ _ hR
  rw [nativeCreatorPath_eq]
  exact (creatorFromH_differentiable u _ hs).comp 0
    (actual_fine_H_arc_deriv (targetCut N) U e a).differentiableAt

theorem nativeRemoverPath_differentiable (β:ℝ) {c:SU2→ℝ} (hc:IsCutoff c)
    (U:GaugeField (N*2)) (e:Paper.Lattice N×Fin 4) (a:Fin 3) (u:ℝ) (hU:wilsonWeight β c U≠0) :
    DifferentiableAt ℝ (nativeRemoverPath U e a u) 0 := by
  have hR := (wilsonFamily N β hc).regular U hU
  have hs : ‖YM.CF.slack (fineHPath (targetCut N) U e a 0)‖<1 := by
    rw [fineHPath_zero]
    exact actual_regular_slack _ _ hR
  rw [nativeRemoverPath_eq]
  exact (removerFromH_differentiable u _ hs).comp 0
    (actual_fine_H_arc_deriv (targetCut N) U e a).differentiableAt

/-- Passing an actual group difference bound to a *separately proved*
derivative in the same continuous two-root-leg norm. -/
theorem arc_derivative_root_bound (a:Fin 3) (p:Component N)
    {F:ℝ→FieldOp N} {F':FieldOp N} (hF:HasDerivAt F F' 0) (C:ℝ)
    (h:∀ᶠ t in 𝓝[≠] (0:ℝ),rootCost localRate p (F t-F 0)≤C*linkCost (markArc a t)) :
    rootCost localRate p F'≤C*‖adjointDirection a‖ := by
  have hG0: Paper.adjoint (markArc a 0)=1 := by rw [markArc_zero,Paper.adjoint_one]
  have hG : Tendsto (fun t:ℝ=>t⁻¹•(Paper.adjoint (markArc a t)-1)) (𝓝[≠] (0:ℝ)) (𝓝 (adjointDirection a)) := by
    simpa only [zero_add,hG0] using (adjoint_markArc_deriv a).tendsto_slope_zero
  have hL : Tendsto (fun t:ℝ=>rootCost localRate p (t⁻¹•(F t-F 0))) (𝓝[≠] (0:ℝ)) (𝓝 (rootCost localRate p F')) := by
    exact (root_continuous localRate p).continuousAt.tendsto.comp (by simpa only [zero_add] using hF.tendsto_slope_zero)
  have hR : Tendsto (fun t:ℝ=>C*‖t⁻¹•(Paper.adjoint (markArc a t)-1)‖)
      (𝓝[≠] (0:ℝ)) (𝓝 (C*‖adjointDirection a‖)) := tendsto_const_nhds.mul hG.norm
  apply le_of_tendsto_of_tendsto hL hR
  filter_upwards [h] with t ht
  rw [root_smul,norm_smul,Real.norm_eq_abs]
  unfold linkCost at ht
  apply (mul_le_mul_of_nonneg_left ht (abs_nonneg t⁻¹)).trans
  ring_nf
  exact le_rfl

def derivativeFactor (u:ℝ) (a:Fin 3) : ℝ :=
  8*HMarkConstant*tensorMarkCost u*‖adjointDirection a‖

/-- Literal first-mark derivative of both original D_u tensors, with
the same rooted endpoint norm, the exact Pauli-generator normalization,
and volume-independent (1+u)e^{-u/2} cost. -/
theorem actual_native_heat_arc_derivatives (β:ℝ) {c:SU2→ℝ} (hc:IsCutoff c)
    (U:GaugeField (N*2)) (e:Paper.Lattice N×Fin 4) (a:Fin 3) (p:Component N) (hp:p.1=e.1)
    (hU:wilsonWeight β c U≠0) {u:ℝ} (hu:0≤u) :
    HasDerivAt (nativeCreatorPath U e a u) (deriv (nativeCreatorPath U e a u) 0) 0 ∧
    HasDerivAt (nativeRemoverPath U e a u) (deriv (nativeRemoverPath U e a u) 0) 0 ∧
    rootCost localRate p (deriv (nativeCreatorPath U e a u) 0)≤derivativeFactor u a ∧
    rootCost localRate p (deriv (nativeRemoverPath U e a u) 0)≤derivativeFactor u a := by
  have hC := (nativeCreatorPath_differentiable β hc U e a u hU).hasDerivAt
  have hR := (nativeRemoverPath_differentiable β hc U e a u hU).hasDerivAt
  have hnear := support_eventually_ne_zero β hc U e (markArc_continuous a) (markArc_zero a) hU
  have hnearP := hnear.filter_mono (show 𝓝[≠] (0:ℝ)≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  unfold derivativeFactor
  refine ⟨hC,hR,?_,?_⟩
  · refine arc_derivative_root_bound a p hC (8*HMarkConstant*tensorMarkCost u) ?_
    filter_upwards [hnearP] with t ht
    rw [nativeCreatorPath_zero]
    change rootCost localRate p (reindexOp N (targetCut N) (linkedCreator (turnFine U e (markArc a t)) u)-
      reindexOp N (targetCut N) (linkedCreator U u)) ≤
      8*HMarkConstant*tensorMarkCost u*linkCost (markArc a t)
    exact (literal_fine_group_mark β hc U e (markArc a t) p hp hU ht hu).1
  · refine arc_derivative_root_bound a p hR (8*HMarkConstant*tensorMarkCost u) ?_
    filter_upwards [hnearP] with t ht
    rw [nativeRemoverPath_zero]
    change rootCost localRate p (reindexOp N (targetCut N) (linkedRemover (turnFine U e (markArc a t)) u)-
      reindexOp N (targetCut N) (linkedRemover U u)) ≤
      8*HMarkConstant*tensorMarkCost u*linkCost (markArc a t)
    exact (literal_fine_group_mark β hc U e (markArc a t) p hp hU ht hu).2

#print axioms nativeCreatorPath_differentiable
#print axioms nativeRemoverPath_differentiable
#print axioms arc_derivative_root_bound
#print axioms actual_native_heat_arc_derivatives
end Step18Aux.LocalHeat.Arc
