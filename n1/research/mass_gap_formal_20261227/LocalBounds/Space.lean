import LocalBounds.Hook
import LocalBounds.Null

/-!
# Real frequency conventions for the joint spectral representation

The spatial inner product in the chart and in the odd columns is
Euclidean. All four coordinates use the same positive Fourier phase on
the left. The right translation supplies the negative phase.
-/
noncomputable section
open Set
open scoped InnerProductSpace
namespace XuGap
namespace Compose
end Compose
open Compose

set_option maxHeartbeats 800000
set_option maxRecDepth 4000

def Compose.merge : (ℝ × Spatial) →L[ℝ] Spacetime :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => Fin.cases p.1 (fun i => p.2 i)
      map_add' := by
        intro p q
        funext i
        cases i using Fin.cases <;> simp
      map_smul' := by
        intro r p
        funext i
        cases i using Fin.cases <;> simp }

def Compose.covector : (ℝ × Spatial) →L[ℝ] Momentum :=
  coordinates.symm.toContinuousLinearMap.comp merge

theorem Compose.split_merge (p : ℝ × Spatial) :
    merge p 0 = p.1 ∧ Hook.spatial (merge p) = p.2 := by
  refine ⟨rfl,?_⟩
  ext i
  rfl

theorem Compose.merge_split (x : Spacetime) : merge (x 0,Hook.spatial x) = x := by
  funext i
  cases i using Fin.cases <;> rfl

theorem Compose.pairing (x : Spacetime) (p : ℝ × Spatial) :
    ⟪coordinates.symm x,covector p⟫_ℝ = p.1 * x 0 + ⟪Hook.spatial x,p.2⟫_ℝ := by
  rw [PiLp.inner_apply,Fin.sum_univ_succ,PiLp.inner_apply]
  congr 1

theorem Compose.covector_norm (p : ℝ × Spatial) :
    ‖covector p‖ ^ 2 = p.1^2 + ‖p.2‖^2 := by
  have h := pairing (merge p) p
  change ⟪covector p,covector p⟫_ℝ = _ at h
  rwa [real_inner_self_eq_norm_sq,(split_merge p).1,(split_merge p).2,
    real_inner_self_eq_norm_sq,← sq] at h

def Compose.axis : Momentum := covector (1,0)

theorem Compose.axis_unit : ‖axis‖ = 1 := by
  have h : ‖axis‖ ^ 2 = 1 := by simpa [axis] using covector_norm (1,0)
  nlinarith [norm_nonneg axis]

theorem Compose.axis_read (p : ℝ × Spatial) : ⟪axis,covector p⟫_ℝ = p.1 := by
  have h := pairing (merge (1,0)) p
  rw [(split_merge _).1,(split_merge _).2] at h
  simpa only [Prod.fst,Prod.snd,mul_one,inner_zero_left,add_zero] using h

theorem Compose.perpendicular (p : ℝ × Spatial) :
    ‖covector p - ⟪axis,covector p⟫_ℝ • axis‖ = ‖p.2‖ := by
  rw [axis_read,axis,← map_smul,← map_sub]
  have hz : p - p.1 • ((1,0) : ℝ × Spatial) = (0,p.2) := by ext <;> simp
  rw [hz]
  have h : ‖covector (0,p.2)‖ ^ 2 = ‖p.2‖^2 := by simpa using covector_norm (0,p.2)
  nlinarith [norm_nonneg (covector (0,p.2)),norm_nonneg p.2]

theorem Compose.bounded_forward {p : ℝ × Spatial} (hp : ‖p.2‖ ≤ p.1) :
    ‖covector p‖ ≤ 2*p.1 := by
  nlinarith [covector_norm p,norm_nonneg p.2,norm_nonneg (covector p)]

def Compose.cap (E : ℝ) : Set Momentum :=
  {p | ‖p - ⟪axis,p⟫_ℝ • axis‖ ≤ ⟪axis,p⟫_ℝ ∧ ⟪axis,p⟫_ℝ ≤ E}

theorem Compose.cap_bound {p : Momentum} {E : ℝ} (h : p ∈ cap E) :
    ‖p‖ ≤ 2*E := by
  have ht := norm_add_le (p - ⟪axis,p⟫_ℝ • axis) (⟪axis,p⟫_ℝ • axis)
  have hp : 0 ≤ ⟪axis,p⟫_ℝ := (norm_nonneg _).trans h.1
  rw [sub_add_cancel,norm_smul,Real.norm_of_nonneg hp,axis_unit,mul_one] at ht
  linarith [h.1,h.2]

theorem Compose.cap_compact (E : ℝ) : IsCompact (cap E) := by
  have h1 : Continuous (fun p : Momentum => ⟪axis,p⟫_ℝ) := continuous_const.inner continuous_id
  have h2 : IsClosed (cap E) := (isClosed_le (continuous_id.sub (h1.smul continuous_const)).norm h1).inter
    (isClosed_le h1 continuous_const)
  apply (isCompact_closedBall (0:Momentum) (2*E)).of_isClosed_subset h2
  exact fun p hp => by simpa [Metric.mem_closedBall] using cap_bound hp

theorem Compose.cap_mem {p : ℝ × Spatial} {E : ℝ} (hp : ‖p.2‖ ≤ p.1) (he : p.1 ≤ E) :
    covector p ∈ cap E := by
  change ‖covector p - _ • axis‖ ≤ _ ∧ _ ≤ E
  rw [perpendicular,axis_read]
  exact ⟨hp,he⟩

theorem Compose.cap_scale {p : Momentum} {E : ℝ} (hp : p ∈ cap E) {r : ℝ} (hr : 0 ≤ r) :
    r • p ∈ cap (r*E) := by
  change ‖r • p - ⟪axis,r • p⟫_ℝ • axis‖ ≤ ⟪axis,r • p⟫_ℝ ∧ ⟪axis,r • p⟫_ℝ ≤ r*E
  rw [real_inner_smul_right,← smul_smul,← smul_sub,norm_smul,Real.norm_of_nonneg hr]
  exact ⟨mul_le_mul_of_nonneg_left hp.1 hr,mul_le_mul_of_nonneg_left hp.2 hr⟩

#print axioms XuGap.Compose.split_merge
#print axioms XuGap.Compose.merge_split
#print axioms XuGap.Compose.pairing
#print axioms XuGap.Compose.covector_norm
#print axioms XuGap.Compose.axis_unit
#print axioms XuGap.Compose.axis_read
#print axioms XuGap.Compose.perpendicular
#print axioms XuGap.Compose.bounded_forward
#print axioms XuGap.Compose.cap_bound
#print axioms XuGap.Compose.cap_compact
#print axioms XuGap.Compose.cap_mem
#print axioms XuGap.Compose.cap_scale
end XuGap
