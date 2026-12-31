import TargetReconstruction.Energy.Slope.Average

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Remove.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 Recover ordinary convergence from clipped convergence with a common
positive multiplier floor. No upper control on the energy is involved. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeDag LatticeDag.Energy

variable {X : Model}


theorem unclip {x u a ε : ℝ} (p : 0 < a) (h : a ≤ u) (t : 0 < ε)
    (e : clip (u*x) + clip (-(u*x)) < min 1 (a * ε)) : |x| < ε := by
  have b : clip (u*x) < min 1 (a * ε) :=
    lt_of_le_of_lt (le_add_of_nonneg_right (clip_nonneg _)) e
  have c : clip (-(u*x)) < min 1 (a * ε) :=
    lt_of_le_of_lt (le_add_of_nonneg_left (clip_nonneg _)) e
  have aux (z : ℝ) (l : clip z < min 1 (a*ε)) : z < u * ε := by
    have y : max z 0 < a * ε := by
      rcases min_lt_iff.mp l with q|q
      · exact (not_lt_of_ge (min_le_left _ _) q).elim
      exact lt_of_lt_of_le q (min_le_right ..)
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) y) (mul_le_mul_of_nonneg_right h t.le)
  apply lt_of_mul_lt_mul_left _ (p.trans_le h).le
  rw [show u * |x| = |u*x| by rw [abs_mul, abs_of_pos (p.trans_le h)] ]
  exact abs_lt.mpr ⟨neg_lt.mp (aux _ c),aux _ b⟩

theorem recover {x u : ℕ → ℝ} {a : ℝ} (p : 0 < a) (h : ∀ i, a ≤ u i)
    (t : Tendsto (fun i => clip (u i * x i) + clip (-(u i * x i))) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [t.eventually (gt_mem_nhds (lt_min one_pos (mul_pos p he)))] with i hi
  rw [Real.dist_eq,sub_zero]
  exact unclip p (h i) he hi

end SlopeSelection
