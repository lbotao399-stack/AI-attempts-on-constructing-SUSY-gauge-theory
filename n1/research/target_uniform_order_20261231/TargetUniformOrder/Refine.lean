import TargetUniformOrder.Data

/-! Preserve the original trajectory while choosing a common cutoff subsequence at each period. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper
variable {c : SU2 → ℝ} {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ}
  {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {k : ℕ} {l : Fin k → Paper.Field} {K : Set (Fin k → Space)}

def thin {α : Type} (φ : ℕ → ℕ → ℕ) (f : ℕ → ℕ → α) (m n : ℕ) := f m (φ m n)

theorem along {P : ℕ → ℕ → Prop} {φ : ℕ → ℕ → ℕ} (hφ : ∀ m, StrictMono (φ m))
    (h : ∀ᶠ m in atTop, ∀ᶠ n in atTop, P m n) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, P m (φ m n) :=
  h.mono fun m hm => (hφ m).tendsto_atTop.eventually hm

theorem Path.thin {φ : ℕ → ℕ → ℕ} (h : Path c N a β Z) (hφ : ∀ m, StrictMono (φ m)) :
    Path c (thin φ N) (thin φ a) (thin φ β) (thin φ Z) where
  cutoff := h.cutoff
  positive m n := h.positive m (φ m n)
  spacing m := (h.spacing m).comp (hφ m).tendsto_atTop
  coupling m := (h.coupling m).comp (hφ m).tendsto_atTop
  period R := along hφ (h.period R)
  blocks m n := h.blocks m (φ m n)

end
end TargetReconstruction.UniformOrder
