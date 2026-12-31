import ChargeLimit.SeparatedSign

/-! A zero-flux current at dates tending to zero with the
observation radius. This proof uses the estimate at its actual
stencil scale. No uniform extrapolation to all dates is assumed. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.Flat
open VacuumSign
variable {K n m p : ℕ} {s t h R J C D L M ρ : ℝ}
variable {A B U : ℝ → ℝ → ℝ} {f g P : ℝ → ℝ}
variable {φ ψ χ ζ : Profile} {j g₄ G : Current}

def radiusPower (K n : ℕ) := (K+2)*(n+3)

lemma power_pos (K n : ℕ) : 0 < radiusPower K n := by
  unfold radiusPower
  positivity

def CurrentBound (p K : ℕ) (A : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s, 1 ≤ s → ∀ t, s⁻¹ ≤ t → A (s^p) t ≤ C / s^(K+2)

lemma scale_step (hs : 1 ≤ s) (ht : s⁻¹ ≤ t) (K : ℕ) :
    ((s^(K+2))^5)⁻¹ ≤ t := by
  have hp := zero_lt_one.trans_le hs
  rw [← pow_mul]
  refine le_trans ?_ ht
  exact (inv_le_inv₀ (by positivity) hp).mpr (le_self_pow₀ hs (by omega))

theorem current_estimate (h₀ : Separated n ζ g₄ P 0 C D) (q : Reflection φ g₄)
    (v : Shape φ) (hj : ∀ h ∈ Ioc (0:ℝ) 1, |Δ n h (trace 0 P) 0| ≤ J*h^n)
    (K : ℕ) :
    CurrentBound (radiusPower K n) K (panel (corr φ) g₄) := by
  obtain ⟨Z,p⟩ := h₀.tested q v
  let F := J + (mass (corr φ) * D + (2^n-1)*(Z*C * cost))
  refine ⟨|F|,abs_nonneg _,fun s hs t ht => ?_⟩
  have hp := zero_lt_one.trans_le hs
  have hu := scale_step hs ht K
  have hr : 1 ≤ s^(K+2) := one_le_pow₀ hs
  have hr' : 1 ≤ s^(radiusPower K n) := one_le_pow₀ hs
  have he := p.reading.balance.estimate (J:=J) (by simpa only [zero_div] using hj) hr hu
  rw [trace_zero,zero_div,zero_add,← pow_mul] at he
  rw [h₀.inversion.panel_odd v (zero_lt_one.trans_le hr') ((inv_pos.mpr hp).trans_le ht)]
  have hx : 2*n-3*3 ≠ 0 := (Nat.sub_pos_of_lt p.reading.balance.order).ne'
  refine he.trans ((div_le_div_of_nonneg_right (le_abs_self F) (by positivity)).trans ?_)
  exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hp _) (le_self_pow₀ hr hx)

theorem current_bound (h₀ : Separated n ζ g₄ P 0 C D) (q : Reflection φ g₄)
    (v : Shape φ) (hj : Jet (n-1) P (Icc 0 n) J) (K : ℕ) :
    CurrentBound (radiusPower K n) K (panel (corr φ) g₄) := by
  have hn : 0 < n := by have := h₀.order; omega
  exact current_estimate h₀ q v (fun _ hh => trace_remainder h₀.side hn hj _ hh) K

end ChargeLimit.Flat
