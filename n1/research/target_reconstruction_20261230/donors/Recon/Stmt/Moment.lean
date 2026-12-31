import LatticeDag.Energy.Family

/-!
# The nodes of the leaf `Energy.AnalyticMoment`

After a shift and a scaling the function is bounded by 1 on the unit disk and not small at 0. Zeros in `|z| ≤ 2/3` are divided out one at a time with
the lemma of Schwarz: each division makes the value at 0 larger by the factor `3/2`, so there are at most `-log |f 0| / log (3/2)` steps. The rest has no
zero in `|z| ≤ 2/3`, and Harnack bounds it below on `|z| ≤ 1/3`. A small power of the product of the zeros is integrable, uniformly in their number.
[OA Vacuum energy, Lemma 6 (a)]
-/

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory Metric Set

namespace Recon.Moment

/-- The factor of Blaschke with its zero at `a`. -/
def factor (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

/-- Holomorphic on the open unit disk and bounded by 1. -/
def Schur (f : ℂ → ℂ) : Prop := DifferentiableOn ℂ f (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1

/-- One zero is taken out without loss of the bound. -/
def ExtractZero : Prop := ∀ f, Schur f → ∀ a ∈ ball (0 : ℂ) 1, f a = 0 → ∃ g, Schur g ∧ ∀ z ∈ ball (0 : ℂ) 1, f z = factor a z * g z

/-- All zeros in `|z| ≤ 2/3` are taken out, and their number is bounded. -/
def Factorization : Prop := ∀ f, Schur f → f 0 ≠ 0 → ∃ (q : ℕ) (a : Fin q → ℂ) (g : ℂ → ℂ), Schur g ∧ (∀ i, ‖a i‖ ≤ 2 / 3) ∧
  (∀ z ∈ ball (0 : ℂ) 1, f z = (∏ i, factor (a i) z) * g z) ∧ (∀ z ∈ closedBall (0 : ℂ) (2 / 3), g z ≠ 0) ∧
  q * Real.log (3 / 2) ≤ -Real.log ‖f 0‖ ∧ ‖f 0‖ ≤ ‖g 0‖

/-- The inequality of Harnack for `-log |g|`. -/
def Harnack : Prop := ∀ g, Schur g → (∀ z ∈ closedBall (0 : ℂ) (2 / 3), g z ≠ 0) →
  ∀ z ∈ closedBall (0 : ℂ) (1 / 3), -Real.log ‖g z‖ ≤ 3 * -Real.log ‖g 0‖

/-- The singularities of the zeros, with a small exponent: the bound does not depend on their number. -/
def ZeroMoment : Prop := ∀ (l r ρ : ℝ), 0 < ρ → ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (q : ℕ) (c : Fin q → ℝ) (α : ℝ), 0 ≤ α → α * q ≤ 1 / 2 →
  ∫⁻ t in Icc l r, ENNReal.ofReal (∏ i, (ρ / |t - c i|) ^ α) ≤ K

end Recon.Moment
