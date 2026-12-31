import LatticeDag.Energy.Family

/-!
# The nodes of the leaf `FamilyAnalysis`

`X : Model` has holomorphic functions `F i N`, `FP i N` of the coupling, for the period `i` and the cutoff `N`. We pass to one sequence `c` of cutoffs. The limits are
taken along `c j + l K` for all `l`, because the recursion in the volume raises the cutoff by `K` in each step.

* `Raw`: the holomorphic limits `D`, `P`, `d` of `F`, `FP` and of the derivative of `b`. They exist by `Montel`.
* `Lim`: the real functions on the interval: the vacuum `D`, the ratio `r = P / D` without its removable zeros, the slope `d`.
* The rest of the proof uses only `Lim`.
-/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
open LatticeDag.Energy

namespace Recon.Family

/-! ## Analysis without the model -/

/-- A countable family of bounded sequences of holomorphic functions on a disk has one common subsequence that converges locally uniformly. -/
def Montel : Prop := ∀ (R : ℝ) (G : ℕ → ℕ → ℂ → ℂ) (B : ℕ → ℝ), 0 < R →
  (∀ a N, DifferentiableOn ℂ (G a N) (Metric.ball 0 R) ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, ‖G a N z‖ ≤ B a) →
  ∃ c : ℕ → ℕ, StrictMono c ∧ ∃ g : ℕ → ℂ → ℂ, ∀ a, DifferentiableOn ℂ (g a) (Metric.ball 0 R) ∧
    TendstoLocallyUniformlyOn (fun j => G a (c j)) (g a) atTop (Metric.ball 0 R)

/-- If `0 ≤ P ≤ D` on an interval and `D` has finitely many zeros there, `P / D` extends to an analytic function. -/
def Quotient : Prop := ∀ (lo hi : ℝ) (D P : ℝ → ℝ), lo < hi → AnalyticOnNhd ℝ D (Icc lo hi) → AnalyticOnNhd ℝ P (Icc lo hi) →
  (∀ x ∈ Icc lo hi, 0 ≤ P x ∧ P x ≤ D x) → {x ∈ Icc lo hi | D x = 0}.Finite →
  ∃ r : ℝ → ℝ, AnalyticOnNhd ℝ r (Icc lo hi) ∧ ∀ x ∈ Icc lo hi, 0 ≤ r x ∧ r x ≤ 1 ∧ r x * D x = P x

/-- A zero of an analytic function makes its logarithmic derivative not integrable. -/
def NoZero : Prop := ∀ (lo hi : ℝ) (r : ℝ → ℝ), lo < hi → AnalyticOnNhd ℝ r (Icc lo hi) → (∀ x ∈ Icc lo hi, 0 ≤ r x) →
  (∃ x ∈ Icc lo hi, r x ≠ 0) → IntegrableOn (logDeriv r) (Icc lo hi) → ∀ x ∈ Icc lo hi, 0 < r x

/-! ## The limits -/

variable (X : Model)

/-- The holomorphic limits. -/
structure Raw (c : ℕ → ℕ) (D P d : ℕ → ℕ → ℂ → ℂ) : Prop where
  holo : ∀ i l, DifferentiableOn ℂ (D i l) (Metric.ball 0 X.R) ∧ DifferentiableOn ℂ (P i l) (Metric.ball 0 X.R) ∧
    DifferentiableOn ℂ (d i l) (Metric.ball 0 X.R)
  F : ∀ i l, TendstoLocallyUniformlyOn (fun j => X.F i (c j + l * X.K)) (D i l) atTop (Metric.ball 0 X.R)
  FP : ∀ i l, TendstoLocallyUniformlyOn (fun j => X.FP i (c j + l * X.K)) (P i l) atTop (Metric.ball 0 X.R)
  b : ∀ i l, TendstoLocallyUniformlyOn (fun j => deriv (X.b i (c j + l * X.K))) (d i l) atTop (Metric.ball 0 X.R)

/-- The limit of the vacuum is rarely small, uniformly in the period and in `l`, and it has finitely many zeros. -/
def LimitMoment : Prop := AnalyticMoment → ∀ X : Model, X.Good → ∀ c D P d, StrictMono c → Raw X c D P d →
  (∃ θ > 0, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ i l, ∫⁻ t in Icc X.lo X.hi, ENNReal.ofReal (Real.exp (θ * -(Real.log ‖D i l t‖ / X.V i))) ≤ C) ∧
    ∀ i l, {x ∈ Icc X.lo X.hi | (D i l (x : ℂ)).re = 0}.Finite

/-- The slope of the coupling in the limit. -/
def Slopes : Prop := ∀ X : Model, X.Good → ∀ c D P d, StrictMono c → Raw X c D P d →
  ∃ a > 0, ∃ C : ℝ, ∀ i l, ∀ x ∈ Icc X.lo X.hi, a ≤ (d i l (x : ℂ)).re ∧ (d i l (x : ℂ)).re ≤ C

/-- The energy at a coupling where the limits are not zero: the chain rule for `q ∘ b = FP / F`, and the limit of the derivatives. -/
def EnergyLimit : Prop := ∀ X : Model, X.Good → ∀ c D P d, StrictMono c → Raw X c D P d → ∀ i l, ∀ x ∈ Ioo X.lo X.hi,
  (D i l (x : ℂ)).re ≠ 0 → (P i l (x : ℂ)).re ≠ 0 → Tendsto (fun j => X.en i (c j + l * X.K) x) atTop
    (𝓝 (-(3 / (4 * Real.pi ^ 2)) * (logDeriv (fun y : ℝ => (P i l (y : ℂ)).re / (D i l (y : ℂ)).re) x / (d i l (x : ℂ)).re) / X.V i))

/-- The recursion: the ratio in the volume `i + k` is a ratio in the volume `i` at another coupling, for all but finitely many couplings. The map of the couplings
is injective because the slopes are bounded from both sides. -/
def Recursion : Prop := ∀ X : Model, X.Good → ∀ c D P d, StrictMono c → Raw X c D P d →
  (∀ i l, {x ∈ Icc X.lo X.hi | (D i l (x : ℂ)).re = 0}.Finite) → ∀ i l, ∃ s : Set ℝ, s.Finite ∧ ∀ x ∈ Icc (X.lo + X.C₁) X.hi, x ∉ s →
    ∃ y ∈ Icc X.lo X.hi, (D (i + X.k) l (x : ℂ)).re ≠ 0 ∧ (D i (l + 1) (y : ℂ)).re ≠ 0 ∧
      (P (i + X.k) l (x : ℂ)).re / (D (i + X.k) l (x : ℂ)).re = (P i (l + 1) (y : ℂ)).re / (D i (l + 1) (y : ℂ)).re

/-- The energy per volume of the notes in terms of the ratio and the slope. -/
def en (r d : ℕ → ℕ → ℝ → ℝ) (i l : ℕ) (x : ℝ) : ℝ := -(3 / (4 * Real.pi ^ 2)) * (logDeriv (r i l) x / d i l x) / X.V i

/-- `-log D / V`. -/
def ham (D : ℕ → ℕ → ℝ → ℝ) (i l : ℕ) (x : ℝ) : ℝ := -(Real.log (D i l x) / X.V i)

/-- The limits as real functions on the interval, and all that the rest of the proof uses. -/
structure Lim (c : ℕ → ℕ) (D r d : ℕ → ℕ → ℝ → ℝ) : Prop where
  hD : ∀ i l, AnalyticOnNhd ℝ (D i l) (Icc X.lo X.hi) ∧ (∀ x ∈ Icc X.lo X.hi, 0 ≤ D i l x) ∧ {x ∈ Icc X.lo X.hi | D i l x = 0}.Finite
  hr : ∀ i l, AnalyticOnNhd ℝ (r i l) (Icc X.lo X.hi) ∧ ∀ x ∈ Icc X.lo X.hi, 0 ≤ r i l x ∧ r i l x ≤ 1
  hd : ∀ i l, ContinuousOn (d i l) (Icc X.lo X.hi)
  slope : ∃ a > 0, ∃ C : ℝ, ∀ i l, ∀ x ∈ Icc X.lo X.hi, a ≤ d i l x ∧ d i l x ≤ C
  vacuum : ∀ i l, ∀ x ∈ Icc X.lo X.hi, Tendsto (fun j => (X.F i (c j + l * X.K) x).re) atTop (𝓝 (D i l x))
  ratio : ∀ i l, ∀ x ∈ Icc X.lo X.hi, D i l x ≠ 0 → Tendsto (fun j => X.rat i (c j + l * X.K) x) atTop (𝓝 (r i l x))
  energy : ∀ i l, ∀ x ∈ Ioo X.lo X.hi, D i l x ≠ 0 → r i l x ≠ 0 → Tendsto (fun j => X.en i (c j + l * X.K) x) atTop (𝓝 (en X r d i l x))
  moment : ∃ θ > 0, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ i l, ∫⁻ x in Icc X.lo X.hi, ENNReal.ofReal (Real.exp (θ * ham X D i l x)) ≤ C
  low : ∃ B : ℝ, ∀ i < X.k, ∀ l, ∀ x ∈ Icc X.lo X.hi, Real.exp (-B) ≤ r i l x
  step : ∀ i l, ∃ s : Set ℝ, s.Finite ∧ ∀ x ∈ Icc (X.lo + X.C₁) X.hi, x ∉ s → ∃ y ∈ Icc X.lo X.hi, r (i + X.k) l x = r i (l + 1) y

/-! ## The rest of the proof -/

/-- Growth and moment: the energy is integrable, and its negative part is small in large volumes, uniformly in `l`. -/
def EnergySum : Prop := ∀ X : Model, X.Good → ∀ c D r d, StrictMono c → Lim X c D r d →
  (∀ i l, (∃ x ∈ Icc X.lo X.hi, r i l x ≠ 0) → IntegrableOn (en X r d i l) (Icc X.lo X.hi)) ∧
    ∀ ε > 0, ∀ᶠ i in atTop, ∀ l, (∃ x ∈ Icc X.lo X.hi, r i l x ≠ 0) → ∫ x in Icc X.lo X.hi, max (-(en X r d i l x)) 0 ≤ ε

/-- Induction in the volume: no ratio has a zero. -/
def Positive : Prop := ∀ X : Model, X.Good → ∀ c D r d, StrictMono c → Lim X c D r d →
  (∀ i l, (∃ x ∈ Icc X.lo X.hi, r i l x ≠ 0) → ∀ x ∈ Icc X.lo X.hi, 0 < r i l x) → ∀ i l, ∀ x ∈ Icc X.lo X.hi, 0 < r i l x

/-- The logarithm of the ratio per volume tends to zero, uniformly in the coupling and in `l`: it is multiplied by `Q⁻¹ < 1` in each step, up to the
negative part of the energy. -/
def Vanish : Prop := ∀ X : Model, X.Good → ∀ c D r d, StrictMono c → Lim X c D r d → (∀ i l, ∀ x ∈ Icc X.lo X.hi, 0 < r i l x) →
  (∀ i l, IntegrableOn (en X r d i l) (Icc X.lo X.hi)) →
  (∀ ε > 0, ∀ᶠ i in atTop, ∀ l, ∫ x in Icc X.lo X.hi, max (-(en X r d i l x)) 0 ≤ ε) →
  ∀ ε > 0, ∀ᶠ i in atTop, ∀ l, ∀ x ∈ Icc X.lo X.hi, |-(Real.log (r i l x) / X.V i)| ≤ ε

end Recon.Family
