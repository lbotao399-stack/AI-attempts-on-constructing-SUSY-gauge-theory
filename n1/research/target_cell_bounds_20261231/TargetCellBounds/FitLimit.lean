import TargetCellBounds.GridData

/-! A strictly larger physical side absorbs all endpoint errors on sufficiently fine meshes. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

variable {k M : ℕ} {h : ℝ} {l u : Fin k → Space} {b : Factors k}


theorem eventually_fits {d : ℝ} {a : ℕ → ℝ} {m : ℕ → ℕ}
    (ha : Tendsto a atTop (𝓝 0)) (hd : Tendsto (fun n => (m n : ℝ)*a n) atTop (𝓝 d))
    (hs : ∀ μ, (∑ i, (u i μ - l i μ)) < d) :
    ∀ᶠ n in atTop, Fits (m n) (a n) l u := by
  unfold Fits
  apply eventually_all.mpr
  intro μ
  have ht : Tendsto (fun n => ∑ i, (u i μ - l i μ + a n)) atTop
      (𝓝 (∑ i, (u i μ - l i μ))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    simpa only [add_zero] using ha.const_add (u i μ - l i μ)
  exact ht.eventually_lt hd (hs μ)

theorem eventually_fits_boxes {d : ℝ} {a : ℕ → ℝ} {m : ℕ → ℕ} {w : Fin k → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hd : Tendsto (fun n => (m n : ℝ)*a n) atTop (𝓝 d))
    (hw : (∑ i, w i) < d) :
    ∀ᶠ n in atTop, ∀ l u : Fin k → Space, (∀ i μ, u i μ - l i μ ≤ w i) →
      Fits (m n) (a n) l u := by
  have ht : Tendsto (fun n => ∑ i, (w i + a n)) atTop (𝓝 (∑ i, w i)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    simpa only [add_zero] using ha.const_add (w i)
  filter_upwards [ht.eventually_lt hd hw] with n hn
  exact fun l u hu μ =>
    lt_of_le_of_lt (Finset.sum_le_sum fun i _ => add_le_add (hu i μ) le_rfl) hn

end
end TargetReconstruction.Cells
