import HeldChart.Direction

/-! Choose the chart constant before the lattice. Simultaneous variations along the full link array require only the individual operator bounds. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {x : E} {t D C : ℝ}

theorem all_controls (K : ℕ) :
    ∃ C : ℝ, Control K C ∧ ∀ V : SU2, ∀ y ∈ Metric.closedBall (0 : Fin 3 → ℝ) 1,
      ∀ i ≤ K, ‖iteratedFDeriv ℝ i leftRead (fundamental V, y)‖ ≤ C := by
  have c := (isCompact_range continuous_input).prod
    (isCompact_closedBall (0 : Fin 3 → ℝ) 1)
  obtain ⟨A,p⟩ := control K
  obtain ⟨B,_,b⟩ := finite_bounds c left_smooth K
  exact ⟨max A B,
    ⟨p.large.trans (le_max_left _ _),
      fun V U i h => (p.log V U i h).trans (le_max_left _ _),
      fun V U i h => (p.jac V U i h).trans (le_max_left _ _)⟩,
    fun V y hy i h => (b _ ⟨⟨V,rfl⟩,hy⟩ i h).trans (le_max_right _ _)⟩

variable {J : Type} [Fintype J] (L : J → E →L[ℝ] (Fin 3 → ℝ)) (U : J → SU2)
    (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D) (le : ∀ i, ‖L i‖ ≤ D)
    (h : Control K C)
    (e : ∀ V : SU2, ∀ y ∈ Metric.closedBall (0 : Fin 3 → ℝ) 1,
      ∀ i ≤ K, ‖iteratedFDeriv ℝ i leftRead (fundamental V, y)‖ ≤ C)

include ht lt hd le h e in
theorem left_rate :
    ∀ᶠ w in 𝓝 (0:E), ∀ i, speed K w t (rate K C D) (fun v => fundamental (left L U t v i)) := by
  apply eventually_all.mpr
  intro i
  have a : Continuous (fun w => t • L i w) := by fun_prop
  have small : ∀ᶠ w in 𝓝 0, t • L i w ∈ Metric.closedBall (0 : Fin 3 → ℝ) 1 :=
    (a.tendsto 0) (by simp only [map_zero,smul_zero]; exact Metric.closedBall_mem_nhds _ zero_lt_one)
  filter_upwards [small] with w hw
  have r := ((linear (K := K) (x := w) (L i) ht hd (le i)).pair (fundamental (U i))).post
    ht lt hd (left_smooth.of_le (m := K) (WithTop.coe_le_coe.mpr (show (K:ℕ∞) ≤ ⊤ from le_top)))
    (zero_le_one.trans h.large) (e (U i) _ hw)
  exact r

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.all_controls
#print axioms XuGap.HeldChart.left_rate
