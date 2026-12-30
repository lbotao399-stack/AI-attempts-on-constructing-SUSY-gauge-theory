import SpcJets

/-! The next weight controls the tail on the complement of a compact ball. -/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff SchwartzMap
open GoT
namespace SectorSeparable

theorem tail (r k n : ℕ) (f g : Test) {ε : ℝ} (he : 0 < ε)
    (h : SchwartzMap.seminorm ℂ (k+1) n f + SchwartzMap.seminorm ℂ (k+1) n g ≤ (r : ℝ) * ε)
    (x : E4) (hx : (r : ℝ) < ‖x‖) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(f-g)) x‖ ≤ ε := by
  have hp : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hx
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,← pow_succ']
  exact (SchwartzMap.le_seminorm ℂ (k+1) n (f-g) x).trans
    ((map_sub_le_add (SchwartzMap.seminorm ℂ (k+1) n) f g).trans
      (h.trans (mul_le_mul_of_nonneg_right hx.le he.le)))

theorem seminorm_le (r k n : ℕ) [CompactSpace ↥(Metric.closedBall (0 : E4) (r : ℝ))]
    (f g : Test) {ε : ℝ} (he : 0 < ε)
    (h : SchwartzMap.seminorm ℂ (k+1) n f + SchwartzMap.seminorm ℂ (k+1) n g ≤ (r : ℝ) * ε)
    (small : dist (jet r k n f) (jet r k n g) < ε) :
    SchwartzMap.seminorm ℂ k n (f-g) ≤ ε := by
  refine SchwartzMap.seminorm_le_bound ℂ _ _ _ he.le fun x => ?_
  by_cases hx : ‖x‖ ≤ (r : ℝ)
  · let z : ↥(Metric.closedBall (0 : E4) (r : ℝ)) := ⟨x,by simpa using hx⟩
    have small2 : ‖jet r k n f - jet r k n g‖ < ε :=
      (dist_eq_norm (jet r k n f) (jet r k n g)).symm.trans_lt small
    rw [← jet_sub] at small2
    exact (jet_norm r k n (f-g) z).symm.trans_le
      ((ContinuousMap.norm_coe_le_norm _ z).trans small2.le)
  exact tail r k n f g he h x (lt_of_not_ge hx)

#print axioms SectorSeparable.tail
#print axioms SectorSeparable.seminorm_le
end SectorSeparable
