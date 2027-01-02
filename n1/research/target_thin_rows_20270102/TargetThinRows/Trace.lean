import TargetThinRows.Profile

/-! The propagated array at any requested level on the same chain. The extension by zero is used only beyond the cutoff. -/

namespace TargetThinRows
noncomputable section
open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]

namespace Chain
variable (t : Chain E A)

def trace (n : ℕ) (x : A n) (s : ℕ) : A s :=
  if h : s ≤ n then t.down s (n-s) ((Nat.add_sub_of_le h).symm ▸ x) else 0

theorem trace_down (s k : ℕ) (x : A (s+k)) :
    t.trace (s+k) x s = t.down s k x := by
  have he : ∀ j (eq : s+j=s+k), t.down s j (eq.symm ▸ x) = t.down s k x := by
    intro j eq
    have : j = k := Nat.add_left_cancel eq
    subst j
    rfl
  rw [trace,dif_pos (Nat.le_add_right s k)]
  exact he _ (Nat.add_sub_of_le (Nat.le_add_right s k))

theorem trace_head (n : ℕ) (x : A n) : t.trace n x n = x :=
  t.trace_down n 0 x

theorem trace_step {n s : ℕ} (x : A (n+1)) (h : s ≤ n) :
    t.trace (n+1) x s = t.trace n (t.step n x) s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (t.trace_down s (k+1) x).trans (t.trace_down s k (t.step (s+k) x)).symm

theorem trace_link {n s : ℕ} (x : A n) (h : s < n) :
    t.trace n x s = t.step s (t.trace n x (s+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | hs
    · rw [t.trace_step x le_rfl,trace_head,trace_head]
    · rw [t.trace_step x hs.le,t.trace_step x (Nat.succ_le_of_lt hs)]
      exact ih _ hs

theorem trace_sum {n ν : ℕ} (x : Fin ν → A n) (a : Fin ν → ℂ) (s : ℕ) :
    t.trace n (∑ j, a j • x j) s = ∑ j, a j • t.trace n (x j) s := by
  by_cases h : s ≤ n
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [trace_down,map_sum,map_smul]
  · simp [trace,h]

end Chain

end
end TargetThinRows

#print axioms TargetThinRows.Chain.trace
#print axioms TargetThinRows.Chain.trace_down
#print axioms TargetThinRows.Chain.trace_head
#print axioms TargetThinRows.Chain.trace_link
#print axioms TargetThinRows.Chain.trace_sum
