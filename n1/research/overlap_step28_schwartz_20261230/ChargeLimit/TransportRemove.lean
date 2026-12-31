import ChargeLimit.TransportSum

/-! All the leakage corrections together cost at most half the full tail majorant. The subtracted insertion obeys the same decay up to an explicit local factor. -/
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

lemma Estimates.total_nonneg (e : Estimates T p N) (hs : s ≤ N) :
    0 ≤ p.total s :=
  sum_nonneg fun _ _ => prod_nonneg fun j hj =>
    (e.step j ((mem_Ico.mp hj).2.trans_le hs)).ratio.nonnegative

lemma Estimates.r_bound (e : Estimates T p N) (hs : s ≤ N) (x : E N) :
    ‖T.r N s x‖ ≤ p.total s * (p.tail s N * ‖T.Q N N x‖) := by
  rw [Tower.r,LinearMap.sum_apply]
  exact (norm_sum_le _ _).trans (e.sum_bound hs x)

lemma Estimates.prefix_bound (e : Estimates T p N) (hs : s ≤ N) (x : E N) :
    ‖T.r N s x‖ ≤ 1/2 * (p.tail s N * ‖T.Q N N x‖) :=
  (e.r_bound hs x).trans (mul_le_mul_of_nonneg_right (e.total hs)
    (mul_nonneg (e.tail_pos s).le (norm_nonneg _)))

theorem Estimates.remove_bound (e : Estimates T p N) (hs : s ≤ N) (x : E N) :
    ‖T.push N s (T.remove N x)‖ ≤
      (1 + 4 * p.A s) * (p.tail s N * ‖T.Q N N x‖) := by
  rw [e.cancel hs]
  have hp := (e.frame s hs).pos
  apply (norm_sub_le _ _).trans
  have hd := ((e.sections hs).bound _).trans (mul_le_mul_of_nonneg_left
    (e.prefix_bound hs x) (by positivity))
  exact (add_le_add (e.high hs x) hd).trans (le_of_eq (by ring))

end ChargeLimit.Transport
