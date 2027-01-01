import XuGap.ApartRegions
import XuGap.LocalTransport

/-!
# A common open set of spacelike translations

All letters of a compact word can be moved simultaneously away
from a pair of bounded supports. Use a neighborhood of a single
large spacelike translation, independent of the letter in the word.
-/

noncomputable section
namespace SectorGap.Exterior
open Filter Topology Set Metric XuGap

variable {I : Type*}

theorem remote {K V : Set Momentum} (hk : IsCompact K) (hv : IsCompact V) :
    ∃ x : Momentum, ∀ᶠ a in 𝓝 x, apart (translated a K) V := by
  obtain ⟨j,hj⟩ := (apart_ray zero_lt_one hk hv).exists
  refine ⟨spaceRay j,?_⟩
  filter_upwards [closedBall_mem_nhds (spaceRay j) (show (0:ℝ) < 4 by norm_num)] with a ha
  intro y hy b hb
  have neat : spaceRay j + (y-a) = y - (a-spaceRay j) := by abel
  refine hj (y-a) hy y ?_ b hb
  rw [one_smul,neat,mem_closedBall,dist_eq_norm,sub_sub_cancel,← dist_eq_norm,mul_one]
  exact ha

theorem remote_word (l : List (I × SpaceTest)) (hl : ∀ p ∈ l, HasCompactSupport ⇑p.2)
    {V : Set Momentum} (hv : IsCompact V) :
    ∃ x : Momentum, ∀ᶠ a in 𝓝 x, ∀ p ∈ l, apart (translated a (tsupport p.2)) V := by
  classical
  let K := ⋃ p ∈ l.toFinset, tsupport p.2
  have hK : IsCompact K := l.toFinset.finite_toSet.isCompact_biUnion
    (fun p hp => hl p (List.mem_toFinset.mp hp))
  obtain ⟨x,hx⟩ := remote hK hv
  refine ⟨x,hx.mono fun a ha p hp y hy => ?_⟩
  exact ha y (show y-a ∈ K from mem_iUnion₂.mpr ⟨p,List.mem_toFinset.mpr hp,hy⟩)

#print axioms SectorGap.Exterior.remote
#print axioms SectorGap.Exterior.remote_word
end SectorGap.Exterior
