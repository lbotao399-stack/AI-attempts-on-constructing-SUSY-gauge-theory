import ChargeLimit.TimeHankel

/-! Complete positivity of finite differences on the positive
time line, without a spectral representation. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}

theorem midpoint_decrease
    (p : ∀ s t, 0 < s → 0 < t → 2*f ((s+t)/2) ≤ f s + f t)
    (b : Tail f) (hs : 0 < s) (hst : s ≤ t) : f t ≤ f s := by
  by_contra! hn
  obtain ⟨C,hc⟩ := b
  have ht : 0 < t-s := sub_pos.mpr (hst.lt_of_ne (fun he => hn.ne (congrArg f he)))
  let u (n : ℕ) := s + 2^n * (t-s)
  have hp (n : ℕ) : 0 < u n := add_pos hs (mul_pos (by positivity) ht)
  have he (n : ℕ) : 2^n * (f t-f s) ≤ f (u n) - f s := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have hu : (s+u (n+1))/2 = u n := by unfold u; rw [pow_succ]; ring
      have hh := p _ _ hs (hp (n+1))
      rw [hu] at hh
      rw [pow_succ]
      linarith only [hh,ih]
  have ha := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  have h₁ := ha.atTop_mul_const ht
  have h₂ := ha.atTop_mul_const (sub_pos.mpr hn)
  obtain ⟨n,hn₁,hn₂⟩ := ((h₁.eventually (eventually_ge_atTop 1)).and
    (h₂.eventually (eventually_gt_atTop (C-f s)))).exists
  have hi : 1 ≤ u n := hn₁.trans (le_add_of_nonneg_left hs.le)
  exact hn₂.not_ge ((he n).trans (sub_le_sub_right (hc _ hi) _))

namespace Hankel
variable (p : Hankel f) (b : Tail f)
include p b

theorem decreasing (hs : 0 < s) (hst : s ≤ t) : f t ≤ f s :=
  midpoint_decrease (fun _ _ hu hv => p.midpoint hu hv) b hs hst

theorem all_differences (n : ℕ) (hh : 0 < h) (ht : 0 < t) :
    0 ≤ Δ n h f t := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    match n with
    | 0 => exact p.nonneg ht
    | 1 => exact sub_nonneg.mpr (p.decreasing b ht (le_add_of_nonneg_right hh.le))
    | n+2 =>
      rw [diff_first,diff_first]
      exact ih n (by omega) (p.second hh) (p.second_tail b hh)

theorem extrapolate (hn : 0 < n) (hh : 0 < h) (ht : h ≤ t) :
    f t ≤ predict n h f := by
  refine (p.decreasing b hh ht).trans ?_
  induction n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n ih =>
    rw [predict_succ]
    rcases n with _|n
    · simp
    exact (ih (Nat.succ_pos _)).trans (le_add_of_nonneg_right (p.all_differences b _ hh hh))

end Hankel
end ChargeLimit.VacuumSign
