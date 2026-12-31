import FrameRotations.Stability
import FrameRotations.Labels

/-! Two-sided comparison in the original coordinates, including every cofinal reindexing and a level-dependent bound valid at early indices. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
namespace FrameRotations

variable {M : Free} {T : Theory} {F H : Frame M T}

def Near (F H : Frame M T) : Prop :=
  ∀ N x, Tendsto (fun i => H.J N i ((F.J N i).symm x)) atTop (𝓝 x)

def change (F H : Frame M T) (N i : ℕ) := (F.J N i).symm.trans (H.J N i)

theorem Near.symm (h : Near F H) : Near H F :=
  fun N => backwards (C := change F H N) (h N)

theorem Near.bounded (h : Near F H) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, ‖H.J N i x‖ ≤ C * ‖F.J N i x‖ := by
  let A (i) : M.X N →L[ℂ] M.X N := (change F H N i).toContinuousLinearEquiv
  have q : Tendsto A atTop (𝓝 (1 : M.X N →L[ℂ] M.X N)) := norm_limit (h N)
  obtain ⟨C,b⟩ := q.norm.bddAbove_range
  have k (i) : ‖A i‖ ≤ C := b (Set.mem_range_self i)
  refine ⟨C,(norm_nonneg _).trans (k 0),fun i x => ?_⟩
  have e : A i (F.J N i x) = H.J N i x := by
    change H.J N i ((F.J N i).symm (F.J N i x)) = _
    rw [LinearEquiv.symm_apply_apply]
  exact (congrArg norm e.symm).le.trans (((A i).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (k i) (norm_nonneg _)))

theorem Near.to_map (h : Near F H) {N τ v x} (u : Tendsto τ atTop atTop) (a : F.To N τ v x) :
    H.To N τ v x := by
  obtain ⟨z,e,t⟩ := a
  refine ⟨z,e,?_⟩
  have q := varying (fun i => (change F H N (τ i)).toLinearMap)
    (fun y => (h N y).comp u) t
  simpa only [change,LinearEquiv.coe_coe,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply] using q

theorem Near.to_iff (h : Near F H) {N τ v x} (u : Tendsto τ atTop atTop) :
    F.To N τ v x ↔ H.To N τ v x := ⟨h.to_map u,h.symm.to_map u⟩

end FrameRotations

#print axioms FrameRotations.Near.symm
#print axioms FrameRotations.Near.bounded
#print axioms FrameRotations.Near.to_map
#print axioms FrameRotations.Near.to_iff
