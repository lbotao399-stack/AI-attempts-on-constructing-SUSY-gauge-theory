import TargetThinRows.Splitting

/-! Reading the residual at each successive scale determines a unique corrected leading coefficient. -/

namespace TargetThinRows
noncomputable section
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]

namespace Chain
variable (t : Chain E A)

def effective : (s : ℕ) → A s → E
  | 0, x => t.read 0 x
  | s+1, x => t.read (s+1) x + t.up s (effective s (t.step s (t.rem (s+1) x)))

def error (s : ℕ) (x : A s) : A s := x - t.column s (t.effective s x)

theorem descend_error (s : ℕ) (x : A (s+1)) :
    t.step s (t.error (s+1) x) = t.error s (t.step s (t.rem (s+1) x)) := by
  rw [error, effective, map_add, ← sub_sub, ← rem, map_sub, intertwine, error]

theorem shift (s : ℕ) (x : A s) (v : E) :
    t.effective s (x - t.column s v) = t.effective s x - v := by
  cases s with
  | zero => rw [effective, effective, map_sub, on_column]
  | succ s =>
    rw [effective, effective, subtract, map_sub, on_column]
    abel

theorem error_shift (s : ℕ) (x : A s) (v : E) :
    t.error s (x - t.column s v) = t.error s x := by
  rw [error, shift, map_sub, error]
  abel

theorem correction (s : ℕ) (x : A (s+1)) :
    t.effective (s+1) x - t.read (s+1) x =
      t.up s (t.effective s (t.step s (t.rem (s+1) x))) := by
  rw [effective, add_sub_cancel_left]

end Chain

end
end TargetThinRows

#print axioms TargetThinRows.Chain.effective
#print axioms TargetThinRows.Chain.error
#print axioms TargetThinRows.Chain.descend_error
#print axioms TargetThinRows.Chain.shift
#print axioms TargetThinRows.Chain.error_shift
#print axioms TargetThinRows.Chain.correction
