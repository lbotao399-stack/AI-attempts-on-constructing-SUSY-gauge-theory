import MassLift.Cut

/-! Reassemble every inside test, with no conditions across the seam. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}

theorem apply_sum {ι : Type*} (s : Finset ι) (f : ι → Test) (x : E4) :
    (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, SchwartzMap.add_apply, ih]

theorem assemble {i : ℕ} {V : Label} {δ : ℝ} {f : Test}
    (ha : 0 < D.a₀) (hδ : 0 < δ) (hin : Inside tr i δ [(V,f)]) :
    let M := latticeSize D.a₀ (tr.side i)
    f = ∑ n ∈ tiles M, cut ha (gridVec D (offset M n)) f := by
  intro M
  ext x
  rw [apply_sum]
  change f x = ∑ n ∈ tiles M, boxMask D.a₀ (x - gridVec D (offset M n)) * f x
  rw [← Finset.sum_mul]
  by_cases hf : f x = 0
  · simp [hf]
  have hx (j : Fin 4) : |x j| ≤ tr.side i := by
    have h := hin (V,f) (by simp) x (subset_tsupport f hf) j
    linarith [abs_nonneg (x j)]
  exact (congrArg (· * f x) (window_total D ha hx)).trans (one_mul _)
    |>.symm

theorem grid_neg (D : Notes tr) (q : Fin 4 → ℤ) : gridVec D (-q) = -gridVec D q := by
  ext j
  change D.a₀ * (((-q) j : ℤ) : ℝ) = -(D.a₀ * (q j : ℝ))
  simp

theorem cut_inside {i : ℕ} {δ : ℝ} {V : Label} {f : Test}
    (ha : 0 < D.a₀) (hin : Inside tr i δ [(V,f)])
    (q : Fin 4 → ℤ) :
    Inside tr i δ [(V,cut ha (gridVec D q) f)] := by
  intro p hp x hx
  obtain rfl := List.mem_singleton.mp hp
  exact hin _ (List.mem_singleton_self _) x (cut_sub ha (gridVec D q) f hx)

theorem return_inside {i : ℕ} {δ : ℝ} {V : Label} {f : Test}
    (ha : 0 < D.a₀) (h : 2 * D.a₀ ≤ tr.side i / 2 - δ) (q : Fin 4 → ℤ) :
    Inside tr i δ [shiftM (gridVec D (-q)) (V,cut ha (gridVec D q) f)] := by
  rw [grid_neg]
  intro p hp x hx j
  obtain rfl := List.mem_singleton.mp hp
  have a := cut_return ha (gridVec D q) f hx
  rw [Metric.mem_closedBall, dist_zero_right] at a
  simpa using (PiLp.norm_apply_le x j).trans (a.trans h)

#print axioms MassLift.apply_sum
#print axioms MassLift.assemble
#print axioms MassLift.grid_neg
#print axioms MassLift.cut_inside
#print axioms MassLift.return_inside

end MassLift
end
