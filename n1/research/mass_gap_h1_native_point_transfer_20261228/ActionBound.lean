import D4Bridge.GraphInterpolation
import XuGap.ContinuumSector

/-! A countable closed cover controls every energy seminorm after a Lorentz transformation. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H} (L : LorentzAction J Λ)

def graphPatch (n : ℕ) : Set Λ :=
  {g | ∀ (x : J.resolution.smooth) (p j : ℕ),
    (1+(j:ℝ))^p * ‖J.resolution.band j ((L.motion g).W x)‖ ≤
    (1+(n:ℝ))^p * (2 * J.resolution.pieces.p (p+2) x)}

theorem graph_patch_closed (n : ℕ) : IsClosed (graphPatch L n) := by
  simp only [graphPatch,setOf_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun p => isClosed_iInter fun j => ?_
  exact isClosed_le (continuous_const.mul
    (((J.resolution.band j).continuous.comp (L.continuous x)).norm)) continuous_const

theorem graph_patch_mem (g : Λ) : ∃ n, g ∈ graphPatch L n := by
  obtain ⟨K,hK,e⟩ := L.bounded g
  obtain ⟨n,hn⟩ := exists_nat_gt K
  have k : EnergyLipschitz (L.momentum g) n :=
    fun p hp => (e p hp).trans (mul_le_mul_of_nonneg_right hn.le ((norm_nonneg _).trans hp))
  refine ⟨n,fun x m j => ?_⟩
  have u := (J.resolution.band j).continuous.comp (L.motion g).W.continuous
  have t := (u.tendsto (x:H)).comp (J.resolution.exhaustive x)
  apply le_of_tendsto (t.norm.const_mul ((1+(j:ℝ))^m))
  filter_upwards with b
  simp only [Function.comp_apply,map_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity :
    0 ≤ (1+(j:ℝ))^m)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ =>
    (L.motion g).weight (Nat.cast_nonneg n) k x m j i)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (J.resolution.pieces.weight_sum m b x) (by positivity)

theorem graph_patch_bound {g : Λ} {n : ℕ} (h : g ∈ graphPatch L n)
    (x : J.resolution.smooth) (m : ℕ) :
    J.resolution.pieces.p m (L.transform g x) ≤
      (1+(n:ℝ))^m * (2 * J.resolution.pieces.p (m+2) x) :=
  J.resolution.pieces.least (h x m)

#print axioms XuGap.NativeSchwartz.graphPatch
#print axioms XuGap.NativeSchwartz.graph_patch_closed
#print axioms XuGap.NativeSchwartz.graph_patch_mem
#print axioms XuGap.NativeSchwartz.graph_patch_bound
end XuGap.NativeSchwartz
