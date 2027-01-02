import GramBorel
import GramGlue
import GramRadial

/-! Smooth even functions of one variable descend through the square map.
The output is smooth on the entire line, including the singular value zero. -/
namespace Paper.ConnectedCutoff
open scoped ContDiff

theorem gram_square {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (he : Function.Even u) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ ∀ t : ℝ, h (t^2) = u t := by
  obtain ⟨f,hf,hc,hd⟩ := gram_radial hu he
  obtain ⟨g,hg,hj⟩ := gram_borel fun n => f n 0
  obtain ⟨h,hh,hr⟩ := gram_glue f hc hd g hg hj
  refine ⟨h,hh,fun t => ?_⟩
  rw [hr _ (sq_nonneg t),hf _ (sq_nonneg t),Real.sqrt_sq_eq_abs]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht,he t]

end Paper.ConnectedCutoff
