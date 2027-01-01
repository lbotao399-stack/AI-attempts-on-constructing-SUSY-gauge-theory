import SlopeSelection.Facts

/-! Complete finite prefixes along the exact size-preserving diagonals. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy
open SlopeSelection

namespace FirstPeriod

variable {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ}

/-- A row can be used when it and all its shift predecessors satisfy the price. -/
def safe (G : ℕ → ℕ → Prop) (k : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | i+1, N => G (i+1) N ∧ safe G k i (N+k)

/-- The last safe row, paired with its own cutoff. At fixed period this changes
only finitely many cutoffs. The first row is supplied at every cutoff. -/
def anchor (G : ℕ → ℕ → Prop) (k : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, N => (0,N)
  | i+1, N => by
    classical
    exact if safe G k (i+1) N then (i+1,N) else anchor G k i (N+k)

variable {G : ℕ → ℕ → Prop} {k i N : ℕ}

theorem anchor_eq (h : safe G k i N) : anchor G k i N = (i,N) := by
  cases i with
  | zero => rw [anchor]
  | succ i => rw [anchor, if_pos h]

theorem anchor_step (G : ℕ → ℕ → Prop) (k i N : ℕ) :
    (anchor G k (i+1) N = (i+1,N) ∧ anchor G k i (N+k) = (i,N+k)) ∨
      anchor G k (i+1) N = anchor G k i (N+k) := by
  by_cases h : safe G k (i+1) N
  · left
    refine ⟨anchor_eq h, ?_⟩
    rw [safe] at h
    exact anchor_eq h.2
  · exact Or.inr (by rw [anchor, if_neg h])

theorem anchor_valid (h : ∀ N, G 0 N) (k i N : ℕ) :
    (anchor G k i N).1 ≤ i ∧ G (anchor G k i N).1 (anchor G k i N).2 := by
  induction i generalizing N with
  | zero => rw [anchor]; exact ⟨le_rfl, h N⟩
  | succ i ih =>
    rw [anchor]
    split
    · rename_i ok
      rw [safe] at ok
      exact ⟨le_rfl, ok.1⟩
    · exact ⟨(ih _).1.trans (Nat.le_succ _), (ih _).2⟩

theorem anchor_eventual (h : ∀ i, ∀ᶠ N in atTop, G i N) (k i : ℕ) :
    ∀ᶠ N in atTop, anchor G k i N = (i,N) := by
  suffices H : ∀ᶠ N in atTop, safe G k i N from H.mono fun _ => anchor_eq
  induction i with
  | zero => exact Eventually.of_forall fun _ => by rw [safe]; trivial
  | succ i ih =>
    have t : Tendsto (fun N : ℕ => N+k) atTop atTop :=
      tendsto_atTop_mono (fun N => Nat.le_add_right N k) tendsto_id
    exact ((h _).and (t.eventually ih)).mono fun N hn => by rw [safe]; exact hn

end FirstPeriod

#print axioms FirstPeriod.anchor_eq
#print axioms FirstPeriod.anchor_step
#print axioms FirstPeriod.anchor_valid
#print axioms FirstPeriod.anchor_eventual
