import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace LateForestChordZero

theorem partial_four_negative :
    (1:ℚ)-2+4/3-4/9+4/45 = -1/45 := by norm_num

theorem tail_ratio (n : ℕ) (hn : 1 ≤ n) :
    (4:ℝ) ≤ ((n:ℝ)+1)*((n:ℝ)+2) := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h)]

theorem paired_tail_nonpositive (a : ℕ → ℝ) (h : ∀ n, a (n+1) ≤ a n) (N:ℕ) :
    ∑ k ∈ Finset.range N, (- a (2*k+5) + a (2*k+6)) ≤ 0 := by
  apply Finset.sum_nonpos
  intro k hk
  have hh := h (2*k+5)
  have he : 2*k+5+1 = 2*k+6 := by omega
  rw [he] at hh
  linarith

theorem scaled_zero (t r : ℝ) (ht : 4 < t) (hr : 0<r) (hr4 : r<4) :
    0<r/t ∧ r/t<1 := by
  have hpos:0<t := by linarith
  exact ⟨div_pos hr hpos, (div_lt_one hpos).mpr (lt_trans hr4 ht)⟩

theorem weighted_four_square (q a b c d : ℝ) (hq : 0≤q) :
    q*(a+b+c+d)^2 ≤ (3+q)*(q*(a^2+b^2+c^2)+d^2) := by
  have h0 := mul_nonneg hq (show 0≤(a-b)^2+(a-c)^2+(b-c)^2 by positivity)
  nlinarith only [h0,sq_nonneg (q*a-d),sq_nonneg (q*b-d),sq_nonneg (q*c-d)]

theorem weighted_energy (p C a b c d S : ℝ) (hp:0≤p) (hC:0<C)
    (hd:d^2≤C*S) :
    p*(a+b+c+d)^2 ≤ (3+p*C)*(p*(a^2+b^2+c^2)+S) := by
  have h := weighted_four_square (p*C) a b c d (by positivity)
  have h1 : (3+p*C)*(p*C*(a^2+b^2+c^2)+d^2) ≤
      (3+p*C)*(p*C*(a^2+b^2+c^2)+C*S) :=
    mul_le_mul_of_nonneg_left (by linarith only [hd]) (by positivity)
  have h2 : C*(p*(a+b+c+d)^2) ≤ C*((3+p*C)*(p*(a^2+b^2+c^2)+S)) := by
    nlinarith only [h.trans h1]
  exact le_of_mul_le_mul_left h2 hC

theorem small_s_stability (E pX M s : ℝ) (hE:0≤E) (hs:0≤s)
    (h:pX≤M*E) (hb:s*M≤1) :
    0≤E-s*pX := by
  have h1:=mul_le_mul_of_nonneg_left h hs
  have h2:=mul_le_mul_of_nonneg_right hb hE
  nlinarith only [h1,h2]

theorem rational_triple_gain :
    (1/2:ℚ)*(1-(4*(12/13)^3-3*(12/13))) - 3*(1-12/13) =
       355/4394 := by norm_num

theorem rational_gain_positive : (0:ℚ)<355/4394 := by norm_num

#print axioms partial_four_negative
#print axioms tail_ratio
#print axioms paired_tail_nonpositive
#print axioms scaled_zero
#print axioms weighted_four_square
#print axioms weighted_energy
#print axioms small_s_stability
#print axioms rational_triple_gain
#print axioms rational_gain_positive
end LateForestChordZero