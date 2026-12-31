import TargetReconstruction.Statements.EnergyInputs

/-!
# Reading a pair of period and cutoff at the last good pair on its diagonal

`G i N` says that the pair of period `i` and cutoff `N` is good. The diagonals are `(i + 1, N) → (i, N + K)`: these two pairs have the same size. `anchor` keeps a pair if it and all its successors on the diagonal are good, else it
goes on to the next pair. At a fixed period this changes finitely many cutoffs only.

Port to Lean 4.32 of `n1/research/overlap_first_period_20261231/FirstPeriod/Prefix.lean` (#2545, Guo Shaoyang).
-/

namespace TargetReconstruction.Energy.Floor
open Filter

/-- The pair and all its successors on the diagonal are good; nothing is asked of the first period. -/
def safe (G : ℕ → ℕ → Prop) (K : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | i + 1, N => G (i + 1) N ∧ safe G K i (N + K)

open Classical in
/-- The first safe pair on the diagonal. -/
noncomputable def anchor (G : ℕ → ℕ → Prop) (K : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, N => (0, N)
  | i + 1, N => if safe G K (i + 1) N then (i + 1, N) else anchor G K i (N + K)

variable {G : ℕ → ℕ → Prop} {K i N : ℕ}

theorem anchor_eq (h : safe G K i N) : anchor G K i N = (i, N) := by
  cases i with
  | zero => rw [anchor]
  | succ i => rw [anchor, if_pos h]

theorem anchor_step (G : ℕ → ℕ → Prop) (K i N : ℕ) :
    (anchor G K (i + 1) N = (i + 1, N) ∧ anchor G K i (N + K) = (i, N + K)) ∨ anchor G K (i + 1) N = anchor G K i (N + K) := by
  by_cases h : safe G K (i + 1) N
  · refine .inl ⟨anchor_eq h, ?_⟩
    rw [safe] at h
    exact anchor_eq h.2
  · exact .inr (by rw [anchor, if_neg h])

theorem anchor_valid (h : ∀ N, G 0 N) (K i N : ℕ) : (anchor G K i N).1 ≤ i ∧ G (anchor G K i N).1 (anchor G K i N).2 := by
  induction i generalizing N with
  | zero => rw [anchor]; exact ⟨le_rfl, h N⟩
  | succ i ih =>
    rw [anchor]
    split
    · rename_i ok
      rw [safe] at ok
      exact ⟨le_rfl, ok.1⟩
    · exact ⟨(ih _).1.trans (Nat.le_succ _), (ih _).2⟩

theorem anchor_eventual (h : ∀ i, ∀ᶠ N in atTop, G i N) (K i : ℕ) : ∀ᶠ N in atTop, anchor G K i N = (i, N) := by
  suffices H : ∀ᶠ N in atTop, safe G K i N from H.mono fun _ => anchor_eq
  induction i with
  | zero => exact .of_forall fun _ => by rw [safe]; trivial
  | succ i ih => exact ((h _).and ((tendsto_add_atTop_nat K).eventually ih)).mono fun N hn => by rw [safe]; exact hn

end TargetReconstruction.Energy.Floor
