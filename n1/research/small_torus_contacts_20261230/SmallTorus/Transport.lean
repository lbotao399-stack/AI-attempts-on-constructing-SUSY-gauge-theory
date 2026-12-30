import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# The difference of one insertion on two tori

The recursion of `n1/research/mass_gap_20261227/gap_periodic_functional_dec27.md` (3), (4), with explicit constants.
`K s` bounds the array of the insertion on the large torus at level `s`, `D s` its difference to the array on the small
torus, `B s` the loss of one step and `exp (-c u_s)` the cost of a path around the small torus. Level `N` is microscopic.
-/

namespace SmallTorus

open Real

/-- The difference is exponentially small **relative to the array on the large torus**, at every level and with a constant that depends
on nothing. So a small insertion stays small on the small torus. -/
theorem transport {N : ℕ} {K D B u : ℕ → ℝ} {c : ℝ} (hK : ∀ s, 0 ≤ K s) (hB : ∀ s, 0 ≤ B s)
    (start : D N ≤ 2 * K N * exp (-(c * u N) / 2))
    (step : ∀ s < N, D s ≤ B s * (D (s + 1) + exp (-(c * u s)) * K (s + 1)))
    (grow : ∀ s < N, K (s + 1) ≤ B s * K s)
    (rate : ∀ s < N, 3 * (c * u s) ≤ c * u (s + 1))
    (loss : ∀ s < N, B s ≤ exp (c * u s / 8))
    (delay : ∀ s < N, 1 ≤ c * u s) :
    ∀ s ≤ N, D s ≤ 2 * K s * exp (-(c * u s) / 2) := by
  intro s hs
  refine Nat.decreasingInduction' (P := fun s => D s ≤ 2 * K s * exp (-(c * u s) / 2)) ?_ hs start
  intro s hs _ ih
  set x := c * u s with hx
  set y := exp (-x / 4) with hy
  have y0 : 0 < y := exp_pos _
  have y1 : y ≤ 4 / 5 := by
    have h1 : exp (-x / 4) ≤ exp (-(1 / 4)) := exp_le_exp.2 (by linarith [delay s hs])
    have h2 : exp (-(1 / 4) : ℝ) ≤ 4 / 5 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      linarith [add_one_le_exp (1 / 4 : ℝ)]
    exact h1.trans h2
  have e2 : exp (-x / 2) = y ^ 2 := by rw [hy, ← exp_nat_mul]; congr 1; push_cast; ring
  have e4 : exp (-x) = y ^ 4 := by rw [hy, ← exp_nat_mul]; congr 1; push_cast; ring
  have b2 : B s * B s ≤ y⁻¹ := by
    calc B s * B s ≤ exp (x / 8) * exp (x / 8) :=
          mul_le_mul (loss s hs) (loss s hs) (hB s) (exp_pos _).le
      _ = y⁻¹ := by rw [hy, ← exp_add, ← exp_neg]; congr 1; ring
  have e6 : exp (-(c * u (s + 1)) / 2) ≤ y ^ 6 := by
    have : y ^ 6 = exp (-(3 * x) / 2) := by rw [hy, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [this]; exact exp_le_exp.2 (by linarith [rate s hs])
  have k0 := hK s
  have k1 := hK (s + 1)
  have h1 : D (s + 1) + exp (-x) * K (s + 1) ≤ K (s + 1) * (2 * y ^ 6 + y ^ 4) := by
    rw [e4]; nlinarith [mul_le_mul_of_nonneg_left e6 k1]
  have p0 : 0 ≤ 2 * y ^ 6 + y ^ 4 := by positivity
  calc D s ≤ B s * (D (s + 1) + exp (-x) * K (s + 1)) := step s hs
    _ ≤ B s * (K (s + 1) * (2 * y ^ 6 + y ^ 4)) := mul_le_mul_of_nonneg_left h1 (hB s)
    _ ≤ B s * (B s * K s * (2 * y ^ 6 + y ^ 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (grow s hs) p0) (hB s)
    _ = B s * B s * (K s * (2 * y ^ 6 + y ^ 4)) := by ring
    _ ≤ y⁻¹ * (K s * (2 * y ^ 6 + y ^ 4)) := mul_le_mul_of_nonneg_right b2 (mul_nonneg k0 p0)
    _ = K s * y ^ 2 * (2 * y ^ 3 + y) := by field_simp; ring
    _ ≤ K s * y ^ 2 * 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : y ^ 3 ≤ (4 / 5) ^ 3 := pow_le_pow_left₀ y0.le y1 3
        linarith
    _ = 2 * K s * exp (-(c * u s) / 2) := by rw [← hx, e2]; ring

end SmallTorus
