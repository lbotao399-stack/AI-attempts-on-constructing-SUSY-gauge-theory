import PairedWords.Difference

/-! A compact common region for all small translations of one profile. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT LatticeGap LatticeDag.BoundsSplit
open scoped ContDiff
open scoped Pointwise

def region (f : Test) (r : ℝ) := tsupport f + Metric.closedBall 0 r

theorem region_compact {f : Test} (hf : HasCompactSupport f) (r : ℝ) :
    IsCompact (region f r) :=
  (show IsCompact (tsupport f) from hf).add (isCompact_closedBall _ _)

theorem move_mem {v : E4} {r : ℝ} (h : ‖v‖ ≤ r) (f : Test) :
    tsupport (shiftT v f) ⊆ region f r :=
  fun _ e => ⟨_,shiftT_supp e,v,by simpa [Metric.mem_closedBall] using h,sub_add_cancel _ _⟩

theorem base_mem (f : Test) {r : ℝ} (hr : 0 ≤ r) : tsupport f ⊆ region f r :=
  fun _ e => ⟨_,e,0,Metric.mem_closedBall_self hr,add_zero _⟩

theorem retain_supp {v : E4} {r : ℝ} (h : ‖v‖ ≤ r)
    {f : Test} (hf : HasCompactSupport f) :
    tsupport (⇑(shiftT v f - f)) ⊆ region f r := by
  apply closure_minimal _ (region_compact hf r).isClosed
  intro x hx
  by_contra hn
  have h1 := image_eq_zero_of_nmem_tsupport (mt (@move_mem v r h f x) hn)
  have h2 := image_eq_zero_of_nmem_tsupport (mt (@base_mem f r ((norm_nonneg _).trans h) x) hn)
  apply hx
  change (shiftT v f) x - f x = 0
  rw [h1,h2,sub_zero]

#print axioms PairedWords.region
#print axioms PairedWords.region_compact
#print axioms PairedWords.move_mem
#print axioms PairedWords.base_mem
#print axioms PairedWords.retain_supp

end PairedWords
end
