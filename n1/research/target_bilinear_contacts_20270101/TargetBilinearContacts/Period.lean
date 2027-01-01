import TargetBilinearContacts.Finite

/-! Positive periodic normalization by a locally finite sum. The cell test will be independent of the mesh. -/

namespace TargetBilinearContacts
open Paper Filter TargetReconstruction
open scoped Real ContDiff Topology
noncomputable section
variable {d : ℝ}
def denom (hd : 0 < d) (x : Space) : ℝ := ∑' m : Cell, (window hd) (x + move d m)

theorem translate (hd : 0 < d) (x : Space) (n : Cell) :
    denom hd (x + move d n) = denom hd x := by
  unfold denom
  rw [← (Equiv.addLeft n).tsum_eq (fun m => (window hd) (x + move d m))]
  refine tsum_congr fun m => ?_
  change _ = (window hd) (x + move d (n+m))
  rw [move_sum,add_assoc]

theorem smooth (hd : 0 < d) : ContDiff ℝ ∞ (denom hd) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨S,hS⟩ := box hd x
  have h : ContDiff ℝ ∞ (fun y : Space => ∑ m ∈ S, (window hd) (y + move d m)) :=
    ContDiff.sum fun m _ => (window hd).contDiff.comp (contDiff_id.add contDiff_const)
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0:ℝ)<1)] with y hy
  exact tsum_eq_sum (hS y hy)

theorem floor_one (hd : 0 < d) (x : Space) : 1 ≤ denom hd x := by
  obtain ⟨S,hS⟩ := box hd x
  obtain ⟨m,hm⟩ := cover hd x
  have hx := hS x (by simp)
  have a : (window hd) (x + move d m) = 1 := by
    apply (window hd).one_of_mem_closedBall
    rwa [Metric.mem_closedBall,dist_zero_right]
  have c : m ∈ S := by
    by_contra g
    exact one_ne_zero (a.symm.trans (hx m g))
  rw [denom, tsum_eq_sum hx]
  exact a.ge.trans (Finset.single_le_sum (f := fun j => (window hd) (x + move d j))
    (fun _ _ => (window hd).nonneg) c)

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.denom
#print axioms TargetBilinearContacts.translate
#print axioms TargetBilinearContacts.smooth
#print axioms TargetBilinearContacts.floor_one
