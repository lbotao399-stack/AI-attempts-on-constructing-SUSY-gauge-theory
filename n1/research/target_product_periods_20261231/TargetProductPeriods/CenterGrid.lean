import TargetProductPeriods.RegularGrid
import TargetProductPeriods.RawData

/-! One cutoff works for all mesh refinements and all prescribed periods on an admissible grid. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

theorem centered_grid :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ c : SU2 → ℝ,
      ∀ (d : ℕ → ℝ) (M : ℕ → ℕ → ℕ+) (β : ℕ → ℕ → ℝ)
        (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ),
      (∀ m, 0 < d m) → Tendsto d atTop atTop →
      (∀ m, Tendsto (fun n => (M m n : ℝ)) atTop atTop) →
      (∀ m, Tendsto (β m) atTop atTop) →
      (∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) →
      Path c (tiledSize B M) (fixedSpacing d (tiledSize B M)) β Z ∧
        CenteredRows (tiledSize B M) c ∧
        ∀ m n, (tiledSize B M m n : ℝ) * fixedSpacing d (tiledSize B M) m n = d m := by
  obtain ⟨B₀,h⟩ := centered_cutoffs
  refine ⟨B₀,fun B hB => ?_⟩
  obtain ⟨c,hc⟩ := h B hB
  refine ⟨c,fun d M β Z hd he hM hβ hZ =>
    ⟨fixed_path hc.1 hd he (tiled_growth B hM) hβ hZ,?_,fixed_length d _⟩⟩
  exact Eventually.of_forall fun m => Eventually.of_forall fun n => hc.2 _ ⟨M m n,rfl⟩

end
end TargetReconstruction.UniformOrder
