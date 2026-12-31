import TargetProductPeriods.PeriodProducts
import TargetProductReadings.CenteredRoot

/-! Keep the physical period exactly fixed down each row, with one cutoff for the whole array. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

def fixedSpacing (d : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (m n : ℕ) : ℝ :=
  d m / (N m n : ℝ)

theorem fixed_length (d : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (m n : ℕ) :
    (N m n : ℝ) * fixedSpacing d N m n = d m := by
  have h : 0 < (N m n : ℝ) := by positivity
  exact mul_div_cancel₀ _ h.ne'

theorem fixed_path (hc : IsCutoff c) {d : ℕ → ℝ} (hd : ∀ m, 0 < d m)
    (he : Tendsto d atTop atTop)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hβ : ∀ m, Tendsto (β m) atTop atTop)
    (hZ : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) :
    Path c N (fixedSpacing d N) β Z where
  cutoff := hc
  positive m n := div_pos (hd m) (by positivity)
  spacing m := tendsto_const_nhds.div_atTop (hN m)
  coupling := hβ
  period R := by
    filter_upwards [he.eventually_ge_atTop R] with m hm
    exact Eventually.of_forall fun n => (fixed_length d N m n).symm ▸ hm
  blocks := hZ

end
end TargetReconstruction.UniformOrder
