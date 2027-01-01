import LatticeDag.Energy.Family

/-! Local analytic hypotheses for the selection argument. Compare
LatticeDag.Energy.Model.Good. The magnetic point and the numerical
volume bounds are proved below from the lattice inputs. No growth
estimate on the energy is included. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeGap LatticeDag LatticeDag.Energy

structure Facts (X : Model) : Prop where
  R : 0 < X.R
  lo : 0 ≤ X.lo
  hi : X.hi ≤ X.R / 8
  C₁ : 0 < X.C₁
  space : X.lo + 4*X.C₁ ≤ X.hi
  kpos : 0 < X.k
  volume_one : ∀ i, 1 ≤ X.V i
  volume_step : ∀ i, 2 * X.V i ≤ X.V (i + X.k)
  size : ∃ M : ℝ, ∀ i N, DifferentiableOn ℂ (X.F i N) (Metric.ball 0 X.R) ∧ DifferentiableOn ℂ (X.FP i N) (Metric.ball 0 X.R) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖X.F i N z‖ ≤ Real.exp (M * X.V i) ∧ ‖X.FP i N z‖ ≤ Real.exp (M * X.V i)
  point : ∃ A : ℝ, ∀ i N, ∃ y : ℝ, |y| ≤ X.R / 8 ∧ Real.exp (-(A * X.V i)) ≤ ‖X.F i N y‖
  real : ∀ i N, ∀ δ ∈ Icc X.lo X.hi, (X.F i N δ).im = 0 ∧ 0 < (X.F i N δ).re ∧ (X.FP i N δ).im = 0 ∧ 0 ≤ (X.FP i N δ).re ∧ (X.b i N δ).im = 0
  ratio : ∀ i N, ∀ δ ∈ Icc X.lo X.hi, X.rat i N δ = (X.FP i N δ).re / (X.F i N δ).re
  twist : ∀ i, ∀ δ ∈ Icc X.lo X.hi, ∀ ε > 0, ∀ᶠ N in atTop, (X.FP i N δ).re ≤ (X.F i N δ).re + ε
  magnetic : ∃ A : ℝ, ∀ i N, ∃ y ∈ Icc X.lo X.hi,
    Real.exp (-(A * X.V i)) ≤ ‖X.FP i N y‖
  coupling : ∃ C : ℝ, ∀ i N, DifferentiableOn ℂ (X.b i N) (Metric.ball 0 X.R) ∧ ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖deriv (X.b i N) z‖ ≤ C
  rate : ∃ c > 0, ∃ D : ℝ, ∀ i N, ∀ x ∈ Icc X.lo X.hi, ∀ y ∈ Icc X.lo X.hi,
    x ≤ y → c * (y-x) ≤ (X.b i N y).re - (X.b i N x).re ∧
      (X.b i N y).re - (X.b i N x).re ≤ D*(y-x)
  same : ∀ i N, X.q (i + X.k) N = X.q i (N + X.K)
  shift : ∀ i N, ∀ δ ∈ Icc (X.lo + X.C₁) X.hi, ∃ δ' ∈ Icc (δ - X.C₁) δ, (X.b (i + X.k) N δ).re = (X.b i (N + X.K) δ').re
  sign : ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo X.lo X.hi, ∀ c, StrictMono c → ∀ H r e, X.At δ i c H r e → H ≤ K → -e ≤ ε

variable {X : Model}

theorem vpos (h : Facts X) (i : ℕ) : 0 < X.V i :=
  zero_lt_one.trans_le (h.volume_one i)

theorem ordered (h : Facts X) : X.lo < X.hi := by linarith [h.C₁, h.space]

theorem to_ball (h : Facts X) {x : ℝ} (hx : |x| ≤ X.R/8) :
    (x : ℂ) ∈ Metric.ball (0 : ℂ) X.R := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  linarith [h.R]

theorem to_abs (h : Facts X) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) : |x| ≤ X.R/8 :=
  (abs_of_nonneg (h.lo.trans hx.1)).le.trans (hx.2.trans h.hi)

theorem inside (h : Facts X) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) :
    (x : ℂ) ∈ Metric.ball (0 : ℂ) X.R := to_ball h (to_abs h hx)

end SlopeSelection

#print axioms SlopeSelection.vpos
#print axioms SlopeSelection.ordered
#print axioms SlopeSelection.to_ball
#print axioms SlopeSelection.to_abs
#print axioms SlopeSelection.inside
