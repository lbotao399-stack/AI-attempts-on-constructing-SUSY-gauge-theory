import TargetProductPeriods.TwoScales

/-! Closedness of convergence to a bounded disk under arbitrary small eventual perturbations. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

theorem disk_of_approx {x : ℕ → ℂ} {B : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ z : ℂ, ‖z‖ ≤ B ∧ ∀ᶠ n in atTop, dist (x n) z < ε) :
    Disk x B := by
  have hc : CauchySeq x := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨z,_,hz⟩ := h _ (half_pos hε)
    obtain ⟨M,hM⟩ := eventually_atTop.mp hz
    refine ⟨M,fun n hn m hm => (dist_triangle_right (x n) (x m) z).trans_lt ?_⟩
    linarith [hM n hn,hM m hm]
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨w,hw,le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨z,hz,hxz⟩ := h ε hε
  have hd := le_of_tendsto (hw.dist tendsto_const_nhds) (hxz.mono fun _ hn => hn.le)
  rw [dist_eq_norm] at hd
  linarith [norm_le_norm_sub_add w z]

theorem Disk.scale {x : ℕ → ℂ} {b : ℝ} (h : Disk x b) (z : ℂ) :
    Disk (fun n => z * x n) (‖z‖ * b) := by
  obtain ⟨y,hy,hb⟩ := h
  exact ⟨z*y,hy.const_mul z,(norm_mul z y).trans_le (mul_le_mul_of_nonneg_left hb (norm_nonneg _))⟩

end
end TargetReconstruction.UniformOrder
