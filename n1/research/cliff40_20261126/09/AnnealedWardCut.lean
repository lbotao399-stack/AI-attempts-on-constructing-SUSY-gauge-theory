import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic

namespace AnnealedWardCut

-- Exact two-mass conditional mixture, with no assumption on size of the
-- globally truncated event.
theorem mixture_difference (p g b : ℝ) :
    (1-p)*g + p*b - g = p*(b-g) := by ring

theorem mixture_bound (p g b M : ℝ)
    (hp : 0 ≤ p) (hg : -M ≤ g ∧ g ≤ M) (hb : -M ≤ b ∧ b ≤ M) :
    -(2*M*p) ≤ ((1-p)*g + p*b - g) ∧
      ((1-p)*g + p*b - g) ≤ 2*M*p := by
  rw [mixture_difference]
  constructor
  · nlinarith [mul_nonneg hp (show 0 ≤ b-g+2*M by linarith [hg.2,hb.1])]
  · nlinarith [mul_nonneg hp (show 0 ≤ 2*M-(b-g) by linarith [hg.1,hb.2])]

-- Disjoint exterior bad-collar and interior exit costs; no double charge.
theorem local_union (b e p : ℝ) (_hb : 0 ≤ b) (_he : 0 ≤ e)
    (hp : b+e ≤ p) (M : ℝ) (hM : 0 ≤ M) :
    2*M*b + 2*M*e ≤ 2*M*p := by
  nlinarith [mul_nonneg hM (show 0 ≤ p-b-e by linarith)]

-- Split full inverse decay into equal endpoint and outside-window reserves.
theorem split_length (a b c d R : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : d ≤ a+b+c) (hR : R ≤ a) :
    (d+R)/2 ≤ a+b+c := by linarith

-- Power margin (for beta>=1): beta * polylog^4 * beta^(-M-3)
-- <= beta^(-M) when polylog^4 <= beta and a unit inverse-beta reserve stays.
theorem rate_margin (beta P s : ℝ) (hb : 1 ≤ beta)
    (_hP0 : 0 ≤ P) (hP : P ≤ beta) (hs : 0 ≤ s) :
    beta * P * s ≤ beta^3 * s := by
  have h0 : 0 ≤ beta := by linarith
  have h1 := mul_le_mul_of_nonneg_left hP h0
  have h2 : beta*beta ≤ beta^3 := by
    nlinarith [mul_nonneg (show 0 ≤ beta-1 by linarith) (mul_nonneg h0 h0)]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) hs

#print axioms mixture_difference
#print axioms mixture_bound
#print axioms local_union
#print axioms split_length
#print axioms rate_margin
end AnnealedWardCut
