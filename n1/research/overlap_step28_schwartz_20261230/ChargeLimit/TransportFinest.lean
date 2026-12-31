import ChargeLimit.TransportRemove

/-! The inverse sum at the cutoff. The initial hypothesis concerns the explicit difference with the bare stencil. -/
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

def Priced (T : Tower E) (p : Prices) {N : ℕ} (x : E (N+1)) :=
  ‖x - T.raw (N+1) (T.read (N+1) x)‖ ≤ p.cost N

def allowance (L : ℝ) := 3/200 * L ^ (-(9/10:ℝ))

theorem Estimates.absolute (e : Estimates T p (N+1)) {x : E (N+1)} (h : Priced T p x) :
    ∑ i ∈ range (N+1), ‖T.charge (N+1) (N+1) i x‖ ≤ allowance (p.L N) := by
  apply (e.sum_bound le_rfl x).trans
  rw [p.tail_diag,one_mul,T.Q_top]
  exact (mul_le_mul_of_nonneg_left h (e.total_nonneg le_rfl)).trans
    (e.finest (Nat.lt_succ_self N))

theorem Estimates.leakage (e : Estimates T p (N+1)) {x : E (N+1)} (h : Priced T p x) :
    ‖T.w (N+1) x - T.read (N+1) x‖ ≤ allowance (p.L N) := by
  rw [Tower.w,LinearMap.add_apply,add_sub_cancel_left,Tower.r,LinearMap.sum_apply]
  exact (norm_sum_le _ _).trans (e.absolute h)

theorem Estimates.schedule (e : Estimates T p (N+1)) {x : E (N+1)} (h : Priced T p x) :
    ‖T.w (N+1) x - T.read (N+1) x‖ ≤ 1/50 * p.L N ^ (-(9/10:ℝ)) := by
  have hl := (e.step N (Nat.lt_succ_self N)).ratio.lpos
  exact (e.leakage h).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

lemma allowance_pos (hl : 0 < L) : 0 < allowance L := by
  unfold allowance
  positivity

end ChargeLimit.Transport
