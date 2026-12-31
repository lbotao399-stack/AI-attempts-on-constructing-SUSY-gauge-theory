import ChargeLimit.TransportOrdered

/-! The measured remainder of the divided equation, prior to normalizing by the size of the current. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}

namespace Run
variable {a : Run} {s : ℕ}

lemma Valid.x_bound (h : a.Valid) : ‖a.T.Q (a.n+1) (a.n+1) a.x‖ ≤ a.p.cost a.n := by
  rw [a.T.Q_top]
  exact h.2.first

lemma Valid.y_bound (h : a.Valid) : ‖a.T.Q (a.n+1) (a.n+1) a.y‖ ≤ a.p.cost a.n := by
  rw [a.T.Q_top]
  exact h.2.second

theorem Valid.equation (h : a.Valid) (hs : a.error ≤ 1/10) :
    ‖a.T.Q (a.n+1) (a.n+1) a.equation‖ ≤ 5/2 * a.p.cost a.n := by
  rw [Run.equation,map_sub,map_smul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul]
  exact (add_le_add h.x_bound (mul_le_mul (h.close hs).ratio_size h.y_bound
    (norm_nonneg _) (by norm_num))).trans (le_of_eq (by ring))

theorem Valid.breaking (h : a.Valid) (hs : a.error ≤ 1/10) (hi : s ≤ a.n+1) :
    ‖a.T.push (a.n+1) s a.breaking‖ ≤
      (1 + 4 * a.p.A s) * (a.p.tail s (a.n+1) * (5/2 * a.p.cost a.n)) := by
  have ha := (h.1.frame s hi).pos
  exact (h.1.remove_bound hi a.equation).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.equation hs)
      (h.1.tail_pos s).le) (by positivity))

end Run

end ChargeLimit.Transport
