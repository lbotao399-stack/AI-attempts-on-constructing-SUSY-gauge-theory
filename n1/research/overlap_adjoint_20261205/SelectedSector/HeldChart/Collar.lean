import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A smooth extension staying strictly inside the protected chart, equal to the identity near zero. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem inside {p : E → Prop} (h : ∀ᶠ x in 𝓝 0, p x) :
    ∃ f : E → E, ContDiff ℝ ∞ f ∧ (∀ᶠ x in 𝓝 0, f x = x) ∧ (∀ x, p (f x)) := by
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp h
  let b : ContDiffBump (0 : E) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun x => b x • x, b.contDiff.smul contDiff_id, ?_, ?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds (0:E) b.rIn_pos] with x hx
    rw [b.one_of_mem_closedBall hx, one_smul]
  intro x
  apply hr'
  change dist (b x • x) 0 < r
  by_cases e : r ≤ dist x 0
  · rw [b.zero_of_le_dist e,zero_smul,dist_self]
    exact hr
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
  exact (mul_le_of_le_one_left (norm_nonneg x) b.le_one).trans_lt
    (by simpa [dist_zero_right] using lt_of_not_ge e)

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.inside
