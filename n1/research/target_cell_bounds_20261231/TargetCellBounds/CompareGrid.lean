import TargetCellBounds.MeshVolume

/-! Uniform in the period and centers after the canonical reading agrees with the physical reading in the cutoff limit. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

variable {k : ℕ} {D : Box k} {s : Fin k → Orders} {C E : ℝ}
  {b : Factors k} {z : ℂ} {A B : ℕ → ℂ}


theorem grid_uniform {a : ℕ → ℝ} {m H : ℕ → ℕ} {d : ℝ} {w : Fin k → ℝ}
    (hc : 0 ≤ C) (hr : 1 ≤ E*C)
    (hp : ∀ n, 0 < a n) (hm : ∀ n, NeZero (m n)) (hH : ∀ n, NeZero (H n))
    (ha : Tendsto a atTop (𝓝 0)) (hd : Tendsto (fun n => (m n : ℝ)*a n) atTop (𝓝 d))
    (hw : (∑ i, w i) < d) :
    ∀ᶠ n in atTop, ∀ (l u : Fin k → Space), (∀ i μ, l i μ ≤ u i μ) →
      (∀ i μ, u i μ - l i μ ≤ w i) → ∀ b : Factors k, InBox b (fun i => brick (l i) (u i)) →
      ∀ z : ℂ, GridFills (m n) (H n) (a n) s C E b z →
        ‖z‖ ≤ (E*C)^k * ∏ i, jets (s i) (b i) := by
  filter_upwards [eventually_fits_boxes ha hd hw] with n hn
  intro l u hi hu b hb z hz
  letI := hm n
  letI := hH n
  exact hz.bound (hp n) hi (hn l u hu) hb hc hr

theorem grid_limit {a : ℕ → ℝ} {m H : ℕ → ℕ} {d : ℝ} {w : Fin k → ℝ}
    {l u : Fin k → Space} (hc : 0 ≤ C) (hr : 1 ≤ E*C)
    (hp : ∀ n, 0 < a n) (hm : ∀ n, NeZero (m n)) (hH : ∀ n, NeZero (H n))
    (ha : Tendsto a atTop (𝓝 0)) (hd : Tendsto (fun n => (m n : ℝ)*a n) atTop (𝓝 d))
    (hw : (∑ i, w i) < d) (hi : ∀ i μ, l i μ ≤ u i μ)
    (hu : ∀ i μ, u i μ - l i μ ≤ w i) (hb : InBox b (fun i => brick (l i) (u i)))
    (hf : ∀ᶠ n in atTop, GridFills (m n) (H n) (a n) s C E b (A n))
    (hz : Tendsto B atTop (𝓝 z)) (he : Tendsto (fun n => A n - B n) atTop (𝓝 0)) :
    ‖z‖ ≤ (E*C)^k * ∏ i, jets (s i) (b i) := by
  have ht : Tendsto A atTop (𝓝 z) := by simpa using he.add hz
  refine le_of_tendsto ht.norm ?_
  filter_upwards [grid_uniform (s := s) hc hr hp hm hH ha hd hw,hf] with n hn h'
  exact hn l u hi hu b hb _ h'

end
end TargetReconstruction.Cells
