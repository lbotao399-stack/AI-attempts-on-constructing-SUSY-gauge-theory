import Mathlib

/-! Exact original overlap_schedule_stationary_dec26 §2 recovery:
radius recurrence 1/4 and rate min(double, goal). This is the actual
per-index schedule argument, not uniform-in-index coercivity. -/
noncomputable section
namespace XuGap.ActualStationaryPlateauRecovery948
open Filter Topology

theorem radius_envelope (x:ℕ→ℝ) (B Bin:ℝ)
    (hB:0≤B) (h0:x 0≤Bin)
    (hstep:∀ n,x (n+1)≤B/4+x n/4) :
    ∀ n,x n≤(1/4:ℝ)^n*Bin+B/3 := by
  intro n
  induction n with
  | zero=>simpa using h0.trans (show Bin≤Bin+B/3 by linarith)
  | succ n ih =>
    rw [pow_succ]
    exact (hstep n).trans (by nlinarith)

def rate (a goal :ℝ):ℕ→ℝ
  | 0=>a
  | n+1=>min (2*rate a goal n) goal

theorem rate_formula (a goal:ℝ) (ha:0<a) (h: a≤goal) :
    ∀ n,rate a goal n=min ((2:ℝ)^n*a) goal := by
  intro n
  induction n with
  | zero=>simp [rate,min_eq_left h]
  | succ n ih =>
    rw [rate,ih,pow_succ]
    have hg:0<goal:=ha.trans_le h
    by_cases hn:(2:ℝ)^n*a≤goal
    · rw [min_eq_left hn]
      congr 1
      ring
    · rw [min_eq_right (le_of_not_ge hn),min_eq_right (by linarith)]
      rw [min_eq_right]
      nlinarith [le_of_not_ge hn]

theorem rate_compatible (a goal L:ℝ) (ha:0<a) (h: a≤goal) (hL:12≤L) :
    ∀ n,0<rate a goal n ∧ 6*rate a goal (n+1)≤L*rate a goal n := by
  intro n
  have hn:0<rate a goal n := by
    rw [rate_formula a goal ha h n]
    exact lt_min (by positivity) (ha.trans_le h)
  refine ⟨hn,?_⟩
  rw [rate]
  have hmin:=min_le_left (2*rate a goal n) goal
  nlinarith [mul_nonneg (sub_nonneg.mpr hL) hn.le]

theorem finite_recovery (x:ℕ→ℝ) (B Bin a goal:ℝ)
    (hB:0<B) (ha:0<a) (h: a≤goal)
    (h0:x 0≤Bin) (hstep:∀ n,x (n+1)≤B/4+x n/4) :
    ∃ n0,∀ n≥n0,x n≤B ∧ rate a goal n=goal := by
  have ht:Tendsto (fun n:ℕ=>(1/4:ℝ)^n*Bin) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(1/4:ℝ))
      (by norm_num:(1/4:ℝ)<1)).mul_const Bin
  have hrad : ∀ᶠ n in atTop, x n≤B := by
    filter_upwards [ht.eventually (eventually_lt_nhds (show 0<2*B/3 by positivity))] with n hn
    linarith [radius_envelope x B Bin hB.le h0 hstep n]
  have hpow:Tendsto (fun n:ℕ=>(2:ℝ)^n*a) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ))).atTop_mul_const ha
  have hrate:∀ᶠ n in atTop,rate a goal n=goal := by
    filter_upwards [hpow.eventually_ge_atTop goal] with n hn
    rw [rate_formula a goal ha h,min_eq_right hn]
  obtain ⟨n0,hn0⟩:=eventually_atTop.mp (hrad.and hrate)
  exact ⟨n0,hn0⟩

end XuGap.ActualStationaryPlateauRecovery948
end
#print axioms XuGap.ActualStationaryPlateauRecovery948.radius_envelope
#print axioms XuGap.ActualStationaryPlateauRecovery948.rate_formula
#print axioms XuGap.ActualStationaryPlateauRecovery948.rate_compatible
#print axioms XuGap.ActualStationaryPlateauRecovery948.finite_recovery
