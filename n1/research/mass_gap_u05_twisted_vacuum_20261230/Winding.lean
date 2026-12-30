import TwistedVacuum.Decay

/-! Common lifted arrays. Only the discrepancy of a single step is needed at each scale. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped BigOperators
variable {X : ℕ → ℕ → Type} [∀ s N, PseudoMetricSpace (X s N)]
variable {q : Scale}

abbrev Arrays (Y : ℕ → ℕ → Type) := ∀ s N, Y s N

structure SeamBound (q : Scale) (a p : Arrays X) : Prop where
  bare : ∀ N, dist (a N N) (p N N) ≤ q.source N
  step : ∀ s N, s < N → dist (a s N) (p s N) ≤
    q.source s + q.loss s * dist (a (s+1) N) (p (s+1) N)

variable {a p : Arrays X}

theorem SeamBound.expense (h : SeamBound q a p) (s N : ℕ) (hl : s ≤ N) :
    q.weight s ^ 2 * dist (a s N) (p s N) + ∑ t ∈ Finset.range s, q.cost t ≤
      ∑ t ∈ Finset.range (N+1), q.cost t := by
  induction hl using Nat.decreasingInduction with
  | self =>
    rw [Finset.sum_range_succ,add_comm]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (h.bare N) (sq_nonneg _)) _
  | of_succ s hs ih =>
    rw [Finset.sum_range_succ] at ih
    have hstep := mul_le_mul_of_nonneg_left (h.step s N hs) (sq_nonneg (q.weight s))
    have hnext := mul_le_mul_of_nonneg_right (q.square_next s)
      (dist_nonneg (x := a (s+1) N) (y := p (s+1) N))
    unfold Scale.cost at *
    linarith

def Scale.budget (q : Scale) : ℝ := ∑' t, q.cost t

theorem Scale.budget_nn : 0 ≤ q.budget :=
  tsum_nonneg (fun s => (q.cost_pos s).le)

theorem SeamBound.uniform (h : SeamBound q a p) (s N : ℕ) (hl : s ≤ N) :
    q.weight s ^ 2 * dist (a s N) (p s N) ≤ q.budget := by
  have hv := h.expense s N hl
  have ht := q.series.sum_le_tsum (Finset.range (N+1)) (fun t _ => (q.cost_pos t).le)
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => (q.cost_pos t).le)).trans
    (hv.trans ht)

#print axioms TwistedVacuum.Arrays
#print axioms TwistedVacuum.SeamBound
#print axioms TwistedVacuum.SeamBound.expense
#print axioms TwistedVacuum.Scale.budget
#print axioms TwistedVacuum.Scale.budget_nn
#print axioms TwistedVacuum.SeamBound.uniform

end TwistedVacuum
end
