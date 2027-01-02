import TargetThinRank.Frame

/-! The arrays may have different spaces on every level. The reading is normalized by the column matrix on that level. -/

namespace TargetThinRows
noncomputable section
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]

structure Chain (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : ℕ → Type) [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)] where
  column : ∀ s, E →ₗ[ℂ] A s
  read : ∀ s, A s →ₗ[ℂ] E
  on_column : ∀ s x, read s (column s x) = x
  step : ∀ s, A (s+1) →ₗ[ℂ] A s
  up : ℕ → E ≃L[ℂ] E
  intertwine : ∀ s x, step s (column (s+1) (up s x)) = column s x

namespace Chain
variable (t : Chain E A)

def rem (s : ℕ) (x : A s) : A s := x - t.column s (t.read s x)

theorem vanishes (s : ℕ) (x : A s) : t.read s (t.rem s x) = 0 := by
  rw [rem, map_sub, on_column, sub_self]

theorem subtract (s : ℕ) (x : A s) (v : E) : t.rem s (x - t.column s v) = t.rem s x := by
  simp only [rem, map_sub, on_column]
  abel

def price (s : ℕ) (x : A s) := max ‖t.read s x‖ ‖t.rem s x‖

theorem price_nonneg (s : ℕ) (x : A s) : 0 ≤ t.price s x :=
  (norm_nonneg _).trans (le_max_left ..)

end Chain

end
end TargetThinRows

#print axioms TargetThinRows.Chain
#print axioms TargetThinRows.Chain.rem
#print axioms TargetThinRows.Chain.vanishes
#print axioms TargetThinRows.Chain.subtract
#print axioms TargetThinRows.Chain.price
#print axioms TargetThinRows.Chain.price_nonneg
