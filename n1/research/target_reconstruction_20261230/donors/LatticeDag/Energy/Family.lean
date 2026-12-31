import Mathlib

/-!
# Two closed statements of analysis for the vacuum energy

The closed part of `LatticeDag/Energy/Family.lean` (Lean 4.19), unchanged. The note is `overlap_vacuum_energy_zero_dec26.md` ("Vacuum energy").
-/

noncomputable section

open scoped Topology ENNReal
open MeasureTheory Filter Set

namespace LatticeDag.Energy

/-- **Leaf. Routine. Closed: no lattice.** A holomorphic function with `|f| ≤ e^{MV}` on a disk and `|f| ≥ e^{-AV}` at one point near the centre is
rarely much smaller than `e^{-V}` on the real axis, uniformly in `V`. [Vacuum energy, Lemma 6 (a); Division target §1]
Proof: take out the zeros near the point (Jensen: at most `(M + A) V / log (3/2)`), use Harnack for the rest and the inequality of the means for the zeros.
The last step is merged (`originalU05DeficitFactorSource851`), the factorization is not. -/
def AnalyticMoment : Prop :=
  ∀ R > 0, ∀ M A : ℝ, ∃ θ > 0, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ V > 0, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 R) →
    (∀ z ∈ Metric.ball (0 : ℂ) R, ‖f z‖ ≤ Real.exp (M * V)) → (∃ y : ℝ, |y| ≤ R / 8 ∧ Real.exp (-(A * V)) ≤ ‖f y‖) →
    ∫⁻ t in Icc (-(R / 8)) (R / 8), ENNReal.ofReal (Real.exp (θ * -(Real.log ‖f t‖ / V))) ≤ C

/-- Functions of a complex coupling, for each period and cutoff, and the ratio `q` as a function of the bare coupling. -/
structure Model where
  (R lo hi C₁ : ℝ)
  (k K : ℕ)
  V : ℕ → ℝ
  F : ℕ → ℕ → ℂ → ℂ
  FP : ℕ → ℕ → ℂ → ℂ
  b : ℕ → ℕ → ℂ → ℂ
  q : ℕ → ℕ → ℝ → ℝ

namespace Model
variable (X : Model)

def rat (i N : ℕ) (δ : ℝ) : ℝ := X.q i N (X.b i N δ).re
def en (i N : ℕ) (δ : ℝ) : ℝ := -(3 / (4 * Real.pi ^ 2)) * logDeriv (X.q i N) (X.b i N δ).re / X.V i

/-- The limits at one point, as `LimitsAt`. -/
structure At (δ : ℝ) (i : ℕ) (c : ℕ → ℕ) (H r e : ℝ) : Prop where
  pos : 0 < r
  vacuum : Tendsto (fun j => (X.F i (c j) δ).re) atTop (𝓝 (Real.exp (-(X.V i * H))))
  ratio : Tendsto (fun j => X.rat i (c j) δ) atTop (𝓝 r)
  energy : Tendsto (fun j => X.en i (c j) δ) atTop (𝓝 e)

/-- The estimates, uniform in period and cutoff. -/
structure Good : Prop where
  R : 0 < X.R
  lo : 0 ≤ X.lo
  hi : X.hi ≤ X.R / 8
  C₁ : 0 < X.C₁
  lt : X.lo + X.C₁ < X.hi
  V : ∀ i, 0 < X.V i
  size : ∃ M : ℝ, ∀ i N, DifferentiableOn ℂ (X.F i N) (Metric.ball 0 X.R) ∧ DifferentiableOn ℂ (X.FP i N) (Metric.ball 0 X.R) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖X.F i N z‖ ≤ Real.exp (M * X.V i) ∧ ‖X.FP i N z‖ ≤ Real.exp (M * X.V i)
  point : ∃ A : ℝ, ∀ i N, ∃ y : ℝ, |y| ≤ X.R / 8 ∧ Real.exp (-(A * X.V i)) ≤ ‖X.F i N y‖
  real : ∀ i N, ∀ δ ∈ Icc X.lo X.hi, (X.F i N δ).im = 0 ∧ 0 < (X.F i N δ).re ∧ (X.FP i N δ).im = 0 ∧ 0 ≤ (X.FP i N δ).re ∧ (X.b i N δ).im = 0
  ratio : ∀ i N, ∀ δ ∈ Icc X.lo X.hi, X.rat i N δ = (X.FP i N δ).re / (X.F i N δ).re
  twist : ∀ i, ∀ δ ∈ Icc X.lo X.hi, ∀ ε > 0, ∀ᶠ N in atTop, (X.FP i N δ).re ≤ (X.F i N δ).re + ε
  small : ∃ A : ℝ, ∀ i < X.k, ∀ N, ∀ δ ∈ Icc X.lo X.hi, Real.exp (-A) ≤ (X.FP i N δ).re
  coupling : ∃ C : ℝ, ∀ i N, DifferentiableOn ℂ (X.b i N) (Metric.ball 0 X.R) ∧ ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖deriv (X.b i N) z‖ ≤ C
  rate : ∃ c > 0, ∀ i N, ∀ x ∈ Icc X.lo X.hi, ∀ y ∈ Icc X.lo X.hi, x ≤ y → c * (y - x) ≤ (X.b i N y).re - (X.b i N x).re
  volume : ∃ Q > 1, ∀ i, X.V (i + X.k) = Q * X.V i
  same : ∀ i N, X.q (i + X.k) N = X.q i (N + X.K)
  shift : ∀ i N, ∀ δ ∈ Icc (X.lo + X.C₁) X.hi, ∃ δ' ∈ Icc (δ - X.C₁) δ, (X.b (i + X.k) N δ).re = (X.b i (N + X.K) δ').re
  growth : ∀ η > 0, ∃ C : ℝ, ∀ i, ∀ δ ∈ Ioo X.lo X.hi, ∀ c, StrictMono c → ∀ H r e, X.At δ i c H r e → |e| ≤ C * Real.exp (η * H)
  sign : ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo X.lo X.hi, ∀ c, StrictMono c → ∀ H r e, X.At δ i c H r e → H ≤ K → -e ≤ ε

/-- What `FamilyLeaves` asks, on the interval `[lo + C₁, hi]`. -/
structure Result (c : ℕ → ℕ) (e u ϰ H : ℕ → ℝ → ℝ) : Prop where
  vacuum : ∀ i, ∀ᵐ δ : ℝ ∂volume.restrict (Icc (X.lo + X.C₁) X.hi), Tendsto (fun j => (X.F i (c j) δ).re) atTop (𝓝 (Real.exp (-(X.V i * H i δ))))
  ratio : ∀ i, ∀ᵐ δ ∂volume.restrict (Icc (X.lo + X.C₁) X.hi), Tendsto (fun j => X.rat i (c j) δ) atTop (𝓝 (Real.exp (-(X.V i * u i δ))))
  energy : ∀ i, ∀ᵐ δ ∂volume.restrict (Icc (X.lo + X.C₁) X.hi), Tendsto (fun j => X.en i (c j) δ) atTop (𝓝 (e i δ))
  integrable : ∀ i, IntegrableOn (e i) (Icc (X.lo + X.C₁) X.hi) ∧ IntegrableOn (fun δ => ϰ i δ * e i δ) (Icc (X.lo + X.C₁) X.hi)
  rate : ∃ a > 0, ∃ b, ∀ i, ∀ δ ∈ Icc (X.lo + X.C₁) X.hi, a ≤ ϰ i δ ∧ ϰ i δ ≤ b
  slope : ∀ i, u i X.hi - u i (X.lo + X.C₁) = 4 * ∫ δ in Icc (X.lo + X.C₁) X.hi, ϰ i δ * e i δ
  meas : ∀ i, AEMeasurable (H i) (volume.restrict (Icc (X.lo + X.C₁) X.hi))
  rare : ∃ θ > 0, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ i, ∫⁻ δ in Icc (X.lo + X.C₁) X.hi, ENNReal.ofReal (Real.exp (θ * H i δ)) ≤ C
  volume : ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Icc (X.lo + X.C₁) X.hi, |u i δ| ≤ ε

end Model

/-- **Leaf. Routine. Closed: no lattice.** The limits, the recursion in the volume and its result. [Vacuum energy §§4-7 without the estimates]
The steps of the proof are in `WANTED.md`. -/
def FamilyAnalysis : Prop := AnalyticMoment → ∀ X : Model, X.Good → ∃ c, StrictMono c ∧ ∃ e u ϰ H, X.Result c e u ϰ H

end LatticeDag.Energy
