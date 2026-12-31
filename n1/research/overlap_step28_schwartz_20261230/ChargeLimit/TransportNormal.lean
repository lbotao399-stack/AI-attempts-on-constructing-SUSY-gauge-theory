import ChargeLimit.TransportCost

/-! The normalized one-insertion bound in the charge-minus channel, including both endpoints of the interval. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}

variable {a : Run} {J : ℕ → Pair} {s : ℕ} {δ K : ℝ}

theorem Current.normal (h : Current a J) (e : a.Valid) (hs : a.error ≤ 1/10)
    (hi : s ≤ a.n+1) (hp : a.p.Paid (a.n+1) δ K) :
    ‖a.T.push (a.n+1) s a.breaking‖ / ‖J 0‖ ≤
      50 * K * a.p.ratio 0 s ^ ((1/2:ℝ)+δ) *
        a.p.ratio s (a.n+1) ^ (-1+δ) := by
  have hl := e.1.ratio_pos hi 0
  have hr := e.1.ratio_pos le_rfl s
  apply (h.cost e hs hi).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 50))
    (Real.rpow_nonneg hr.le (-(3/2:ℝ)))).trans
  rw [a.p.ratio_split hi,Real.mul_rpow hl.le hr.le,
    show (-1:ℝ)+δ = (1/2+δ)+(-(3/2)) by ring,Real.rpow_add hr (1/2+δ) (-(3/2))]
  exact le_of_eq (by ring)

theorem Current.normal_explicit (h : Current a J) (e : a.Valid)
    (hs : a.error ≤ 1/10) (hi : s ≤ a.n+1) :
    ‖a.T.push (a.n+1) s a.breaking‖ / ‖J 0‖ ≤
      50 * a.p.ratio 0 s ^ (503/1000:ℝ) *
        a.p.ratio s (a.n+1) ^ (-(997/1000:ℝ)) := by
  have he := h.normal e hs hi e.1.paid
  rwa [mul_one,show (1/2:ℝ)+3/1000 = 503/1000 by norm_num,
    show (-1:ℝ)+3/1000 = -(997/1000) by norm_num] at he

end ChargeLimit.Transport
