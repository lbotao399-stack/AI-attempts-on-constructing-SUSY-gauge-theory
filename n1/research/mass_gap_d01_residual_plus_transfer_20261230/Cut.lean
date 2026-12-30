import MassLift.Window
import MassLift.Factors

/-! Multiplication by translated masks has one bound in all boxes. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}

theorem cut_closed {a : ℝ} (ha : 0 < a) (v : E4) (f : Test) :
    tsupport (fun x => shiftT v (tile ha) x * f x) ⊆ Metric.closedBall v (2*a) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  have h : boxMask a (x - v) ≠ 0 := (mul_ne_zero_iff.mp hx).1
  have hb := window_support ha (subset_tsupport _ h)
  simpa [Metric.mem_closedBall,dist_eq_norm] using hb

def cut {a : ℝ} (ha : 0 < a) (v : E4) (f : Test) : Test :=
  localTest _ ((shiftT v (tile ha)).smooth'.mul f.smooth') (cut_closed ha v f)

theorem cut_sub {a : ℝ} (ha : 0 < a) (v : E4) (f : Test) :
    tsupport (cut ha v f) ⊆ tsupport f :=
  closure_mono fun _ h => (mul_ne_zero_iff.mp h).2

theorem cut_return {a : ℝ} (ha : 0 < a) (v : E4) (f : Test) :
    tsupport (shiftT (-v) (cut ha v f)) ⊆ Metric.closedBall 0 (2*a) := by
  intro x hx
  have h := cut_closed ha v f (shiftT_supp hx)
  simpa [Metric.mem_closedBall,dist_eq_norm] using h

def cutBound {a : ℝ} (ha : 0 < a) (r : ℕ) : ℝ :=
  1 + ∑ n ∈ Finset.range (r+1), ∑ j ∈ Finset.range (n+1),
    (n.choose j : ℝ) * SchwartzMap.seminorm ℂ 0 j (tile ha)

theorem cut_weights {a : ℝ} (ha : 0 < a) (n j : ℕ) :
    0 ≤ (n.choose j : ℝ) * SchwartzMap.seminorm ℂ 0 j (tile ha) :=
  mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)

theorem cut_pos {a : ℝ} (ha : 0 < a) (r : ℕ) : 0 < cutBound ha r :=
  add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun j _ => cut_weights ha n j)

theorem cut_norm {a : ℝ} (ha : 0 < a) (v : E4) {f : Test} {r : ℕ} (h : UnitTest r f)
    {n : ℕ} (hn : n ≤ r) :
    SchwartzMap.seminorm ℂ 0 n (shiftT (-v) (cut ha v f)) ≤ cutBound ha r := by
  refine (shiftT_norm _ _ _).trans ?_
  refine SchwartzMap.seminorm_le_bound ℂ _ _ _ (cut_pos _ _).le fun x => ?_
  rw [pow_zero, one_mul]
  let b := shiftT v (tile ha)
  have u := norm_iteratedFDeriv_mul_le (b.smooth n) (f.smooth n) x (n := n) (by rfl)
  refine u.trans ?_
  unfold cutBound
  refine le_add_of_nonneg_of_le zero_le_one ?_
  refine le_trans ?_ (Finset.single_le_sum
    (fun m _ => Finset.sum_nonneg fun j _ => cut_weights ha m j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  apply Finset.sum_le_sum
  intro j _
  have hx := (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ b j x).trans
    (shiftT_norm v (tile ha) j)
  have hy := (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ f (n-j) x).trans
    (h (n-j) (le_trans (Nat.sub_le _ _) hn))
  exact (mul_le_of_le_one_right (by positivity) hy).trans
    (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))

#print axioms MassLift.cut_closed
#print axioms MassLift.cut
#print axioms MassLift.cut_sub
#print axioms MassLift.cut_return
#print axioms MassLift.cutBound
#print axioms MassLift.cut_weights
#print axioms MassLift.cut_pos
#print axioms MassLift.cut_norm

end MassLift
end
