import ChargeLimit.TransportStep

/-! Size of the high remainder and the lost reading at every intermediate scale. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {E : ℕ → Type} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℂ (E s)]
variable {s i n N : ℕ}
variable {T : Tower E} {p : Prices}

open Finset

def Prices.tail (p : Prices) (s N : ℕ) : ℝ :=
  ∏ j ∈ Ico s N, decay (p.cost j) (p.L j)

lemma Prices.tail_diag (p : Prices) (N : ℕ) : p.tail N N = 1 := by simp [tail]

lemma Prices.tail_step (p : Prices) (hs : s < N) :
    p.tail s N = decay (p.cost s) (p.L s) * p.tail (s+1) N :=
  prod_eq_prod_Ico_succ_bot hs _

lemma Estimates.tail_pos (e : Estimates T p N) (s : ℕ) : 0 < p.tail s N :=
  prod_pos fun j hj => (e.step j (mem_Ico.mp hj).2).ratio.decay_pos

theorem Estimates.high (e : Estimates T p N) (hs : s ≤ N) (x : E N) :
    ‖T.Q N s x‖ ≤ p.tail s N * ‖T.Q N N x‖ := by
  induction hs using Nat.decreasingInduction with
  | self => rw [p.tail_diag,one_mul]
  | of_succ j hj ih =>
    rw [p.tail_step hj,mul_assoc]
    apply (le_add_of_nonneg_right (norm_nonneg (T.z N j x))).trans
    exact (e.step_bound hj x).trans
      (mul_le_mul_of_nonneg_left ih (e.step j hj).ratio.decay_pos.le)

theorem Estimates.high_leak (e : Estimates T p N) (hs : s < N) (x : E N) :
    ‖T.Q N s x‖ + ‖T.z N s x‖ ≤ p.tail s N * ‖T.Q N N x‖ := by
  rw [p.tail_step hs,mul_assoc]
  exact (e.step_bound hs x).trans
    (mul_le_mul_of_nonneg_left (e.high (s:=s+1) hs x) (e.step s hs).ratio.decay_pos.le)

end ChargeLimit.Transport
