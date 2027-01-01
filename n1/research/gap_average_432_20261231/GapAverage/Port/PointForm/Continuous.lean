import GoT.Defs
import GoT.Lib.Shrink

/-! # A limit along all shrinking sequences is continuous in the points

If `B f_j g_j` has a limit `K (x, y)` for all sequences that shrink to `x` and `y`, for each pair in `Z`, then `K` is continuous on `Z`. A diagonal argument. -/

noncomputable section

open Filter Topology GoT Metric

namespace PointForm

theorem shrinks_diagonal {p : E4} {q : ℕ → E4} (hq : ∀ n : ℕ, dist (q n) p < 1 / (2 * ((n : ℝ) + 1))) {e : ℕ → ℕ → Test} (he : ∀ n, ShrinksTo (q n) (e n)) {j : ℕ → ℕ}
    (hj : ∀ n, 2 * n + 1 ≤ j n) : ShrinksTo p fun n => e n (j n) := fun n => by
  obtain ⟨a, b, c⟩ := he n (j n)
  refine ⟨a, b, c.trans (closedBall_subset_closedBall' ?_)⟩
  have h1 : (1 : ℝ) / ((j n : ℝ) + 1) ≤ 1 / (2 * ((n : ℝ) + 1)) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : ((2 * n + 1 : ℕ) : ℝ) ≤ j n := by exact_mod_cast hj n
    push_cast at this; linarith
  have h2 : (1 : ℝ) / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
    have h0 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [one_div, mul_inv, one_div]; ring
  linarith [hq n]

theorem continuousOn_of_shrinks {B : Test → Test → ℂ} {K : E4 × E4 → ℂ} {Z : Set (E4 × E4)}
    (h : ∀ p ∈ Z, ∀ f g, ShrinksTo p.1 f → ShrinksTo p.2 g → Tendsto (fun j => B (f j) (g j)) atTop (𝓝 (K p))) : ContinuousOn K Z := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  by_contra no
  push_neg at no
  choose q hq d far using fun n : ℕ => no (1 / (2 * ((n : ℝ) + 1))) (by positivity)
  choose f hf using fun n => GoT.exists_shrinks (q n).1
  choose g hg using fun n => GoT.exists_shrinks (q n).2
  have ev (n : ℕ) : ∃ j, 2 * n + 1 ≤ j ∧ dist (B (f n j) (g n j)) (K (q n)) < ε / 2 := by
    have a := (h (q n) (hq n) (f n) (g n) (hf n) (hg n)).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    obtain ⟨j, h1, h2⟩ := ((eventually_ge_atTop (2 * n + 1)).and a).exists
    exact ⟨j, h1, h2⟩
  choose j hj near using ev
  have s1 := shrinks_diagonal (p := p.1) (fun n => (le_max_left _ _).trans_lt (d n)) hf hj
  have s2 := shrinks_diagonal (p := p.2) (fun n => (le_max_right _ _).trans_lt (d n)) hg hj
  obtain ⟨n, hn⟩ := ((h p hp _ _ s1 s2).eventually (Metric.ball_mem_nhds _ (half_pos hε))).exists
  have := dist_triangle_left (K (q n)) (K p) (B (f n (j n)) (g n (j n)))
  have b : dist (B (f n (j n)) (g n (j n))) (K p) < ε / 2 := hn
  linarith [far n, near n]

end PointForm
