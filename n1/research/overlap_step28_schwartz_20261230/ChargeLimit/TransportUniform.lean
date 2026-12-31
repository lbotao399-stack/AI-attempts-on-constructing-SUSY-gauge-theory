import ChargeLimit.TransportNormal
import ChargeLimit.TransportReserve

/-! Uniformity of the one-label bound over cutoffs and periods sharing the same pre-ratio budget. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}

theorem Budget.uniform (b : Budget) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : Run, a.Valid → b.Covers a.p (a.n+1) →
      a.error ≤ 1/10 → ∀ J : ℕ → Pair, Current a J → ∀ s, s ≤ a.n+1 →
      ‖a.T.push (a.n+1) s a.breaking‖ / ‖J 0‖ ≤
        K * a.p.ratio 0 s ^ ((1/2:ℝ)+δ) * a.p.ratio s (a.n+1) ^ (-1+δ) := by
  obtain ⟨k,hk⟩ := b.eventual hδ
  refine ⟨50*b.reserve k,mul_pos (by norm_num) (b.reserve_pos k),?_⟩
  intro a e hb hs J hj s hi
  exact hj.normal e hs hi (hb.paid e.1 hδ hk)

theorem Budget.paper (b : Budget) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : Run, a.Valid → b.Covers a.p (a.n+1) →
      a.error ≤ 1/10 → ∀ J : ℕ → Pair, Current a J → ∀ s, s ≤ a.n+1 →
      ‖a.T.push (a.n+1) s a.breaking‖ / ‖J 0‖ ≤
        K * a.p.ratio 0 s ^ ((1/2:ℝ)+δ) * a.p.ratio s (a.n+1) ^ (-1+2*δ) := by
  obtain ⟨K,hK,h⟩ := b.uniform hδ
  refine ⟨K,hK,fun a e hb hs J hj s hi => (h a e hb hs J hj s hi).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (e.1.scale le_rfl _) (by linarith))
    (mul_nonneg hK.le (Real.rpow_nonneg (e.1.ratio_pos hi 0).le _))

end ChargeLimit.Transport
