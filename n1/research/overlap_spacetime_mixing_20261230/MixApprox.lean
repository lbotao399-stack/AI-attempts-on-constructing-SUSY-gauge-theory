import GoT.Defs

/-!
# A weak limit stable under a uniform error on a dense family
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

theorem approximation {a : ι → ℂ} {b : ℂ} {u : ℕ → ι → ℂ} {v : ℕ → ℂ} {e : ℕ → ℝ}
    (h : ∀ n, Tendsto (u n) F (𝓝 (v n)))
    (h' : Tendsto v atTop (𝓝 b)) (d : Tendsto e atTop (𝓝 0))
    (c : ∀ n i, ‖a i - u n i‖ ≤ e n) : Tendsto a F (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  have r : 0 < ε/3 := by positivity
  obtain ⟨n,j,k⟩ := ((d.eventually (gt_mem_nhds r)).and (Metric.tendsto_nhds.mp h' _ r)).exists
  filter_upwards [Metric.tendsto_nhds.mp (h n) _ r] with i t
  have y : dist (a i) (u n i) ≤ e n := by rw [dist_eq_norm]; exact c _ _
  have q := dist_triangle (a i) (u n i) b
  change e n < ε / 3 at j
  linarith [dist_triangle (u n i) (v n) b]

#print axioms SpacetimeMixing.approximation
end SpacetimeMixing
