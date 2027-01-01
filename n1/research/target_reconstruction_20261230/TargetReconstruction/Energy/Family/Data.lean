import TargetReconstruction.Statements.EnergyFamily
import TargetReconstruction.Energy.Slope.Selection

/-!
# What the selection uses of a sequence of schedules

`SliceData` is `RealSlopes.RealData` (#2558, Guo Shaoyang) for one schedule without the two clauses `same` and `shift`, and with its constants as parameters. `FamilyData` asks for these data in every schedule with the same constants, and for the two clauses between the schedules `l` and `l + 1`, for late cutoffs only.
-/

namespace TargetReconstruction.Energy
open Set Filter
open scoped Topology

/-- One schedule, with fixed constants. -/
structure SliceData (M A c D : ℝ) (X : LatticeDag.Energy.Model) : Prop where
  R : 0 < X.R
  lo : 0 ≤ X.lo
  hi : X.hi ≤ X.R / 8
  C₁ : 0 < X.C₁
  space : X.lo + 4 * X.C₁ ≤ X.hi
  kpos : 0 < X.k
  volume_one : ∀ i, 1 ≤ X.V i
  volume_step : ∀ i, 2 * X.V i ≤ X.V (i + X.k)
  size : ∀ i N, DifferentiableOn ℂ (X.F i N) (Metric.ball 0 X.R) ∧ DifferentiableOn ℂ (X.FP i N) (Metric.ball 0 X.R) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖X.F i N z‖ ≤ Real.exp (M * X.V i) ∧ ‖X.FP i N z‖ ≤ Real.exp (M * X.V i)
  point : ∀ i N, ∃ y : ℝ, |y| ≤ X.R / 8 ∧ Real.exp (-(A * X.V i)) ≤ ‖X.F i N y‖
  real : ∀ i N, ∀ δ ∈ Icc X.lo X.hi, (X.F i N δ).im = 0 ∧ 0 < (X.F i N δ).re ∧ (X.FP i N δ).im = 0 ∧ 0 ≤ (X.FP i N δ).re ∧ (X.b i N δ).im = 0
  ratio : ∀ i N, ∀ δ ∈ Icc X.lo X.hi, X.rat i N δ = (X.FP i N δ).re / (X.F i N δ).re
  twist : ∀ i, ∀ δ ∈ Icc X.lo X.hi, ∀ ε > 0, ∀ᶠ N in atTop, (X.FP i N δ).re ≤ (X.F i N δ).re + ε
  magnetic : ∀ i N, ∃ y ∈ Icc X.lo X.hi, Real.exp (-(A * X.V i)) ≤ ‖X.FP i N y‖
  smooth : ∀ i N, ∀ x ∈ Ioo X.lo X.hi, DifferentiableAt ℝ (X.q i N) (X.b i N x).re
  cpos : 0 < c
  rate : ∀ i N, ∀ x ∈ Icc X.lo X.hi, ∀ y ∈ Icc X.lo X.hi, x ≤ y →
    c * (y - x) ≤ (X.b i N y).re - (X.b i N x).re ∧ (X.b i N y).re - (X.b i N x).re ≤ D * (y - x)
  sign : ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo X.lo X.hi, ∀ c, StrictMono c → ∀ H r e, X.At δ i c H r e → H ≤ K → -e ≤ ε

/-- All schedules with the same constants, and the step from `l` to `l + 1`. How late `N` must be in `step` may depend on `l` and `i`. -/
structure FamilyData (X : Family) : Prop where
  slices : ∃ M A c D : ℝ, ∀ l, SliceData M A c D (X.slice l).slope
  step : ∀ l i, ∀ᶠ N in atTop, X.q l (i + X.k) N = X.q (l + 1) i (N + X.K) ∧
    ∀ δ ∈ Icc (X.lo + X.C₁) X.hi, ∃ δ' ∈ Icc (δ - X.C₁) δ, (X.b l (i + X.k) N δ).re = (X.b (l + 1) i (N + X.K) δ').re

end TargetReconstruction.Energy
