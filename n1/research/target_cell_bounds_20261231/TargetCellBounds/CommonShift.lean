import TargetCellBounds.Place
import TargetCellBounds.SpanBoxes
import TargetCellBounds.FitLimit

/-! All compactly supported words in one separated rectangle admit a common mesh placement at every sufficiently fine cutoff. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

open UniformOrder Paper
open scoped SchwartzMap

variable {k : ℕ} {D : Box k}

def Placeable (M : ℕ) (h : ℝ) (D : Box k) : Prop :=
  ∃ (j : Fin 4 → ZMod M) (q : Fin k → Index),
    ∀ b : Factors k, InBox b D → Placed M h j q b

theorem placement_threshold (hD : ∀ i, IsCompact (D i)) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, d₀ ≤ d →
      ∀ (a : ℕ → ℝ) (m : ℕ → ℕ), (∀ n, 0 < a n) → (∀ n, NeZero (m n)) →
        Tendsto a atTop (𝓝 0) → Tendsto (fun n => (m n : ℝ)*a n) atTop (𝓝 d) →
          ∀ᶠ n in atTop, Placeable (m n) (a n) D := by
  obtain ⟨l,u,hi,he⟩ := enclosures hD
  obtain ⟨d₀,h₀,h⟩ := wider l u
  refine ⟨d₀,h₀,fun d hd a m hp hm ha hl => ?_⟩
  filter_upwards [eventually_fits (l := l) (u := u) ha hl
    (fun μ => (h μ).trans_le hd)] with n hn
  letI := hm n
  obtain ⟨j,q,hq⟩ := place_uniform (m n) (hp n) hi hn
  exact ⟨j,q,fun b hb => hq b (he b hb)⟩

end
end TargetReconstruction.Cells
