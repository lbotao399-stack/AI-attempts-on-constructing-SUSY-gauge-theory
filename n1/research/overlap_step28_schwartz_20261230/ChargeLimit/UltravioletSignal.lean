import ChargeLimit.LatticeShort

/-! A separated signal on the regulators themselves. Only the
two-point comparison is used, without assuming a continuum limit. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ultraviolet
open Ordered
variable {N : ℕ+} {k : ℕ} {a r : ℝ}
open Physical Tubes
variable {L : Regulators} {g : Test}
open ChargeLimit.Free
variable {s z : ℕ → ℝ}

theorem signal (hg : Probe g) (hz : Matched s z) (hs : ∀ q, 0 < s q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ q in atTop, ∀ D : Data,
      ‖normPair D g (s q) (z q) - mean g‖ ≤ ‖mean g‖ / 2 →
        ε ≤ ‖pairAt D g 2 (s q)‖ := by
  obtain ⟨β,K,hk,hc,hm⟩ := hz
  let A := (Free.slope * K)⁻¹
  have ha : 0 < A := inv_pos.mpr (mul_pos slope_pos hk)
  have hl := normalization_limit hk hc hm
  have hp := norm_pos_iff.mpr hg.mean_ne
  refine ⟨(A/2)^2 * (‖mean g‖/2),by positivity,?_⟩
  filter_upwards [hl.eventually (lt_mem_nhds (half_lt_self ha))] with q hq
  intro D hd
  have hn : z q ≠ 0 := by
    intro e
    have hh := (half_pos ha).trans hq
    simp [normalization,e] at hh
  have hw : ‖mean g‖/2 ≤ ‖normPair D g (s q) (z q)‖ := by
    have he := norm_sub_norm_le (mean g) (normPair D g (s q) (z q))
    rw [norm_sub_rev] at he
    linarith
  rw [← normalize_pair _ _ (hs q) hn,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ((half_pos ha).trans hq)]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hq.le 2) hw (by positivity) (by positivity)

end ChargeLimit.Ultraviolet
