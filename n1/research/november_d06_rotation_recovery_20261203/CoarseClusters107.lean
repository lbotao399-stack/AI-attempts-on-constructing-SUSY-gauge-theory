import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Finite algebra of the original electric-moment sign budget, conflict
selection, animal entropy and buffered complement. This does not formalize the
native signed transfer, exponential moment, or any continuum or IR statement. -/
namespace D06.CoarseClusters107

/-- A product of positive weights with the true sign has absolute reading
equal to the signed one plus twice its negative-orientation contribution. -/
theorem tilted_total (pos neg B e : ℝ) (h : |pos - neg| ≤ B) (hn : neg ≤ e) :
    pos + neg ≤ B + 2 * e := by
  have h₁ := (abs_le.mp h).2
  linarith

/-- Greedy closed neighborhoods consume at most D vertices each. -/
theorem conflict_fraction (J D m : ℝ) (hD : 0 < D) (h : J ≤ m * D) :
    J / D ≤ m := (div_le_iff₀ hD).mpr h

/-- In four dimensions each unordered plaquette orientation meets two axes. -/
theorem polar_axis (a b c d f : ℝ) (h : a+b+c+d = 2*f) :
    f/2 ≤ max (max a b) (max c d) := by
  have ha := (le_max_left a b).trans (le_max_left (max a b) (max c d))
  have hb := (le_max_right a b).trans (le_max_left (max a b) (max c d))
  have hc := (le_max_left c d).trans (le_max_right (max a b) (max c d))
  have hd := (le_max_right c d).trans (le_max_right (max a b) (max c d))
  linarith

/-- Sign-budget truncation: cost of the unbounded temporal moment is retained. -/
theorem sign_truncation (β κ k : ℝ) (hβ : 0 ≤ β) (hk : k ≤ κ*β/2) :
    -κ*β^2 + β*k ≤ -(κ*β^2/2) := by
  nlinarith [mul_le_mul_of_nonneg_left hk hβ]

/-- Product of placement count and exponential tail when entropy is affordable. -/
theorem absorb_entropy (cost ent : ℝ) (h : ent ≤ cost/2) :
    Real.exp ent * Real.exp (-cost) ≤ Real.exp (-(cost/2)) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-- L/4 neighborhoods of distinct L-separated seeds retain an L/2 gap. -/
theorem separated_collar {X : Type*} [PseudoMetricSpace X] (a b u v : X)
    (L : ℝ) (hab : L < dist a b) (hu : dist a u ≤ L/4)
    (hv : dist v b ≤ L/4) : L/2 < dist u v := by
  have h₁ := dist_triangle a u b
  have h₂ := dist_triangle u v b
  linarith

#print axioms tilted_total
#print axioms conflict_fraction
#print axioms polar_axis
#print axioms sign_truncation
#print axioms absorb_entropy
#print axioms separated_collar
end D06.CoarseClusters107
