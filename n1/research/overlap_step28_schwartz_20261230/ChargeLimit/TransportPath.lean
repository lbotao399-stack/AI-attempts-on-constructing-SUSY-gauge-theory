import ChargeLimit.TransportFamily

/-! Oriented products on half-open intervals. The last factor on the upward leg is the inverse at the finest edge. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {E : ℕ → Type} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℂ (E s)]
variable {s i n N : ℕ}
variable {T : Tower E} {p : Prices}

def down (M : ℕ → Slow) (i : ℕ) : ℕ → Slow
  | 0 => LinearMap.id
  | s+1 => if i ≤ s then (down M i s).comp (M s) else LinearMap.id

def up (M : ℕ → Slow) (i : ℕ) : ℕ → Slow
  | 0 => LinearMap.id
  | s+1 => if i ≤ s then (back (M s)).comp (up M i s) else LinearMap.id

lemma down_self (M : ℕ → Slow) (i : ℕ) : down M i i = LinearMap.id := by
  cases i <;> simp [down]

lemma up_self (M : ℕ → Slow) (i : ℕ) : up M i i = LinearMap.id := by
  cases i <;> simp [up]

lemma down_step (M : ℕ → Slow) (hi : i ≤ s) (x : Read) :
    down M i (s+1) x = down M i s (M s x) := by
  rw [down,if_pos hi]
  rfl

lemma up_step (M : ℕ → Slow) (hi : i ≤ s) (x : Read) :
    up M i (s+1) x = back (M s) (up M i s x) := by
  rw [up,if_pos hi]
  rfl

theorem Estimates.up_down (e : Estimates T p N) (hi : i ≤ s) (hs : s ≤ N) (x : Read) :
    up (T.M N) i s (down (T.M N) i s x) = x := by
  induction s, hi using Nat.le_induction generalizing x with
  | base => rw [up_self,down_self]; rfl
  | succ k h ih =>
    rw [up_step _ h,down_step _ h,ih (by omega),e.undo (s:=k) hs]

theorem Estimates.down_up (e : Estimates T p N) (hi : i ≤ s) (hs : s ≤ N) (x : Read) :
    down (T.M N) i s (up (T.M N) i s x) = x := by
  induction s, hi using Nat.le_induction with
  | base => rw [up_self,down_self]; rfl
  | succ k h ih =>
    rw [up_step _ h,down_step _ h,e.redo (s:=k) hs,ih (by omega)]

end ChargeLimit.Transport
