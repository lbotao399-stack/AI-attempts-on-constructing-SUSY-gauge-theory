import VacuumRank.Envelope
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! The actual integer delay and positive sea fraction, with explicit
finite onsets for defeating a proposed exponential exception. -/

namespace VacuumRank

open Filter

noncomputable def delay (u : ℝ) : ℝ := (⌈Real.sqrt u⌉₊ : ℝ)

noncomputable def fraction (L u : ℝ) := Real.exp (-(Real.log L) * delay u)

theorem integer_power {L : ℝ} (hL : 0 < L) (u : ℝ) :
    fraction L u = (L ^ ⌈Real.sqrt u⌉₊)⁻¹ := by
  rw [fraction, delay, neg_mul, Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hL]

theorem delay_cost {a b c u : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hu : (1 + (2 * a + |b|) / c) ^ 2 < u) :
    b + a * delay u < c * u := by
  have hp : 0 ≤ u := (sq_nonneg _).trans hu.le
  have he : 1 + (2 * a + |b|) / c < Real.sqrt u :=
    (Real.lt_sqrt (by positivity)).2 hu
  have he' : 1 ≤ Real.sqrt u := by
    have hn : 0 ≤ (2 * a + |b|) / c := by positivity
    linarith
  have hm : 2 * a + |b| < Real.sqrt u * c :=
    (div_lt_iff₀ hc).mp (by linarith)
  have hd : delay u ≤ 2 * Real.sqrt u := by
    unfold delay
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg u)]
  calc
    _ ≤ |b| * Real.sqrt u + a * (2 * Real.sqrt u) := by
      exact add_le_add ((le_abs_self b).trans
        (le_mul_of_one_le_right (abs_nonneg _) he')) (mul_le_mul_of_nonneg_left hd ha)
    _ = (2 * a + |b|) * Real.sqrt u := by ring
    _ < Real.sqrt u * c * Real.sqrt u := mul_lt_mul_of_pos_right hm (by linarith)
    _ = c * u := by rw [mul_right_comm, ← sq, Real.sq_sqrt hp, mul_comm]

theorem large_event {L c K b u : ℝ} (k : ℕ)
    (hL : 1 ≤ L) (hc : 0 < c) (hK : 0 < K) (hb : 0 < b)
    (hu : (1 + (2 * (k * Real.log L) + |Real.log K - Real.log b|) / c) ^ 2 < u) :
    K * Real.exp (-c * u) < b * fraction L u ^ k := by
  have h := delay_cost (a := k * Real.log L) (by
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL)) hc hu
  unfold fraction
  rw [← Real.exp_nat_mul, ← Real.exp_log hK, ← Real.exp_log hb,
    ← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp]
  linarith

theorem slower_than_exponential {L c K b : ℝ} (k : ℕ)
    (hL : 1 ≤ L) (hc : 0 < c) (hK : 0 < K) (hb : 0 < b)
    {u p : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    (hp : ∀ᶠ n in atTop, b * fraction L (u n) ^ k ≤ p n) :
    ∀ᶠ n in atTop, K * Real.exp (-c * u n) < p n := by
  filter_upwards [hu.eventually (eventually_gt_atTop
    ((1 + (2 * (k * Real.log L) + |Real.log K - Real.log b|) / c) ^ 2)), hp]
    with n hn hp'
  exact (large_event k hL hc hK hb hn).trans_le hp'

theorem strip_price {D ρ C g : ℝ} (k : ℕ) :
    g / (C * price k (D / ρ)) = (g / (C * price k D)) * ρ ^ k := by
  unfold price
  rw [div_pow]
  field_simp

end VacuumRank

#print axioms VacuumRank.delay
#print axioms VacuumRank.fraction
#print axioms VacuumRank.integer_power
#print axioms VacuumRank.delay_cost
#print axioms VacuumRank.large_event
#print axioms VacuumRank.slower_than_exponential
#print axioms VacuumRank.strip_price
