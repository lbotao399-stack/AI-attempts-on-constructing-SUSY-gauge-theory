import ChargeLimit.TransportSummand

/-! Summing the losses by their exact scalar recursion preserves the finest factor. -/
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

def Prices.total (p : Prices) (s : ℕ) := ∑ i ∈ range s, p.loss i s

lemma Prices.total_succ (p : Prices) (s : ℕ) :
    p.total (s+1) = (p.total s + 1) * leak (p.cost s) (p.L s) := by
  simp only [total,sum_range_succ,add_mul,sum_mul]
  congr 1
  · exact sum_congr rfl fun i hi => p.loss_last (mem_range.mp hi).le
  rw [p.loss_last le_rfl]
  simp [loss]

lemma Estimates.total (e : Estimates T p N) (hs : s ≤ N) : p.total s ≤ 1/2 := by
  induction s with
  | zero => norm_num [Prices.total]
  | succ s ih =>
    have hr := (e.step s hs).ratio
    have ht := ih (by omega)
    rw [p.total_succ]
    exact (mul_le_mul (by linarith : p.total s + 1 ≤ 3/2) hr.gain
      hr.nonnegative (by norm_num)).trans (by norm_num)

theorem Estimates.finest (e : Estimates T p N) (hs : s < N) :
    p.total (s+1) * p.cost s ≤ 3/200 * p.L s ^ (-(9/10:ℝ)) := by
  have hr := (e.step s hs).ratio
  rw [p.total_succ,mul_assoc,mul_comm _ (p.cost s)]
  apply (mul_le_mul (by linarith [e.total hs.le] : p.total s + 1 ≤ 3/2) hr.fine
    (mul_nonneg hr.cpos.le hr.nonnegative) (by norm_num)).trans
  exact le_of_eq (by ring)

theorem Estimates.sum_bound (e : Estimates T p N) (hs : s ≤ N) (x : E N) :
    ∑ i ∈ range s, ‖T.charge N s i x‖ ≤ p.total s * (p.tail s N * ‖T.Q N N x‖) := by
  rw [Prices.total,sum_mul]
  exact sum_le_sum fun i hi => e.charge_bound (mem_range.mp hi) hs x

end ChargeLimit.Transport
