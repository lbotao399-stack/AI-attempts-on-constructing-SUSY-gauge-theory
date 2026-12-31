import ChargeLimit.TransportBreaking

/-! The physical two-component current has its own transport. An inverse bound there gives a lower bound for the normalization. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}

abbrev Pair := Fin 2 → ℂ

def Run.pair (a : Run) : Pair :=
  ![primary a.normalized,secondary a.normalized]

lemma Run.Valid.pair {a : Run} (h : a.Valid) (hs : a.error ≤ 1/10) : 1/4 ≤ ‖a.pair‖ :=
  (h.close hs).coefficient.trans (norm_le_pi_norm a.pair 0)

structure Current (a : Run) (J : ℕ → Pair) : Prop where
  start : J (a.n+1) = a.pair
  inverse : ∀ s, s < a.n+1 → ‖J (s+1)‖ ≤ 4 * Real.sqrt (a.p.L s) * ‖J s‖

variable {a : Run} {J : ℕ → Pair} {s : ℕ}

theorem Current.bound (h : Current a J) (hi : s ≤ a.n+1) :
    ‖J s‖ ≤ a.p.amplify 0 s * ‖J 0‖ := by
  induction s with
  | zero => simp [Prices.amplify]
  | succ s ih =>
    rw [Prices.amplify,Finset.prod_Ico_succ_top (Nat.zero_le s),
      mul_comm _ (4 * _),mul_assoc]
    exact (h.inverse s hi).trans (mul_le_mul_of_nonneg_left (ih (by omega))
      (by positivity))

lemma Current.size (h : Current a J) (e : a.Valid) (hs : a.error ≤ 1/10) :
    1 ≤ 4 * a.p.amplify 0 (a.n+1) * ‖J 0‖ := by
  have he := h.bound le_rfl
  rw [h.start] at he
  linarith [e.pair hs]

lemma Current.pos (h : Current a J) (e : a.Valid) (hs : a.error ≤ 1/10) : 0 < ‖J 0‖ := by
  by_contra! hn
  have he := h.size e hs
  rw [le_antisymm hn (norm_nonneg _),mul_zero] at he
  exact not_le.mpr zero_lt_one he

end ChargeLimit.Transport
