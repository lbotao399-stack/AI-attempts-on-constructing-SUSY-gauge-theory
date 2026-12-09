import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! R108: exact algebraic core of the per-face Brillouin integral certificate.
No probabilistic local limit theorem is being assumed or formalized here. -/
namespace D06.MaxwellProjection108
def low (w n : ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => low w n m + w^m*n

theorem residual (w g : ℝ) (k : ℕ) :
    g-low w ((1-w)*g) k = w^k*g := by
  induction k with
  | zero => simp [low]
  | succ k ih =>
    simp only [low, pow_succ]
    linarith only [ih, show w^k*g-w^k*((1-w)*g) = w^k*w*g by ring]

theorem tail_guard (w g : ℝ) (hw : 0 ≤ w) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (k : ℕ) :
    low w ((1-w)*g) k ≤ g ∧ g ≤ low w ((1-w)*g) k + w^k := by
  have h := residual w g k
  have hh := pow_nonneg hw k
  constructor
  · linarith [mul_nonneg hh hg0]
  · linarith [mul_nonneg hh (sub_nonneg.mpr hg1)]

theorem chord_split (r u : ℝ) (h : u^2 = 4*r^2-r^4) :
    r^2 - (u/2)^2 = r^4/4 := by nlinarith

#print axioms residual
#print axioms tail_guard
#print axioms chord_split
end D06.MaxwellProjection108
