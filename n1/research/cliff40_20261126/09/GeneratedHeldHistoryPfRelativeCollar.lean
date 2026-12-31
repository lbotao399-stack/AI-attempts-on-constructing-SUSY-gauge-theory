import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Finite scalar reductions for the actual generated held-history Pf collar.
The joint gauge kernel and matrix norm geometry are proved in the note. -/
namespace GeneratedHeldHistoryPfCollar

theorem contraction_gap (a m p q E : ℝ)
    (hm : 0 ≤ m) (h : (1-a)^2*p^2 ≤ q) (hE : m*q ≤ E) :
    (m*(1-a)^2)*p^2 ≤ E := by
  have hh := mul_le_mul_of_nonneg_left h hm
  nlinarith

theorem stacked_contraction (a p v t : ℝ)
    (h : p ≤ v+t) (ht : t ≤ a*p) :
    (1-a)*p ≤ v := by linarith

theorem scalar_relative_normalized (r r0 z z0 lo hi : ℝ)
    (hr0 : 0 < r0) (hz0 : 0 < z0) (hlo : 0 < lo) (hhi : 0 < hi)
    (hrl : lo*r0 ≤ r) (hru : r ≤ hi*r0)
    (hzl : lo*z0 ≤ z) (hzu : z ≤ hi*z0) :
    lo/hi ≤ r*z0/(z*r0) ∧ r*z0/(z*r0) ≤ hi/lo := by
  have hz : 0 < z := lt_of_lt_of_le (mul_pos hlo hz0) hzl
  constructor
  · apply (le_div_iff₀ (mul_pos hz hr0)).2
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hhi).2
    have H1 := mul_le_mul_of_nonneg_right hrl (mul_nonneg hz0.le hhi.le)
    have H2 := mul_le_mul_of_nonneg_left hzu (mul_nonneg hlo.le hr0.le)
    nlinarith
  · apply (div_le_iff₀ (mul_pos hz hr0)).2
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hlo).2
    have H1 := mul_le_mul_of_nonneg_right hru (mul_nonneg hz0.le hlo.le)
    have H2 := mul_le_mul_of_nonneg_left hzl (mul_nonneg hhi.le hr0.le)
    nlinarith

theorem two_bound_geometric (u a b : ℝ) (hu : 0 ≤ u)
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (h1 : u ≤ a) (h2 : u ≤ b) :
    u^2 ≤ a*b := by
  have h := mul_le_mul h1 h2 hu ha
  nlinarith

theorem local_trace_majorant (n M d E : ℝ)
    (_hn : 0 ≤ n) (_hM : 0 ≤ M) (h : |E| ≤ n*M*d) :
    |E/2| ≤ n*M*d/2 := by
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem resolvent_relative {R : Type*} [Ring R] (D E A B : R)
    (hAD : A*D=1) (hEB : E*B=1) :
    A-B=A*(E-D)*B := by
  rw [mul_sub, sub_mul, mul_assoc A E B, hEB, mul_one, hAD, one_mul]

#print axioms resolvent_relative
#print axioms contraction_gap
#print axioms stacked_contraction
#print axioms scalar_relative_normalized
#print axioms two_bound_geometric
#print axioms local_trace_majorant
end GeneratedHeldHistoryPfCollar
