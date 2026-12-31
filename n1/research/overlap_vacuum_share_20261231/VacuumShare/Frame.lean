import VacuumShare.Balance

/-! Take the sign and twist fields out of RealData. The remaining data will be supplied by the original lattices. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace VacuumShare

structure Frame (X : Model) : Prop where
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

  magnetic : ∃ A : ℝ, ∀ i N, ∃ y ∈ Icc X.lo X.hi,
    Real.exp (-(A * X.V i)) ≤ ‖X.FP i N y‖
  smooth : ∀ i N, ∀ x ∈ Ioo X.lo X.hi, DifferentiableAt ℝ (X.q i N) (X.b i N x).re
  rate : ∃ c > 0, ∃ D : ℝ, ∀ i N, ∀ x ∈ Icc X.lo X.hi, ∀ y ∈ Icc X.lo X.hi,
    x ≤ y → c * (y-x) ≤ (X.b i N y).re - (X.b i N x).re ∧
      (X.b i N y).re - (X.b i N x).re ≤ D*(y-x)
  same : ∀ i N, X.q (i + X.k) N = X.q i (N + X.K)
  shift : ∀ i N, ∀ δ ∈ Icc (X.lo + X.C₁) X.hi, ∃ δ' ∈ Icc (δ - X.C₁) δ, (X.b (i + X.k) N δ).re = (X.b i (N + X.K) δ').re

def Scaled (X : Model) : Prop :=
  ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo X.lo X.hi, ∀ c, StrictMono c →
    ∀ H r e, X.At δ i c H r e → H ≤ K → -e ≤ ε * (1+r)

variable {X : Model} {x : ℝ}

theorem real_sum (i N : ℕ) (g : Frame X) (hx : x ∈ Icc X.lo X.hi) :
    ((sharePair X).F i N x).re = (X.F i N x).re * ((X.F i N x).re + (X.FP i N x).re) ∧
    ((sharePair X).FP i N x).re = (X.F i N x).re * (X.FP i N x).re := by
  obtain ⟨a,_,p,_⟩ := g.real i N x hx
  simp [sharePair, Complex.mul_re, a, p]

theorem raw_nonneg (i N : ℕ) (g : Frame X) (hx : x ∈ Icc X.lo X.hi) :
    0 ≤ X.rat i N x := by
  obtain ⟨_,a,_,p,_⟩ := g.real i N x hx
  rw [g.ratio i N x hx]
  exact div_nonneg p a.le

theorem balanced_ratio (i N : ℕ) (g : Frame X) (hx : x ∈ Icc X.lo X.hi) :
    (sharePair X).rat i N x = damp ((X.FP i N x).re / (X.F i N x).re) :=
  congrArg damp (g.ratio i N x hx)

theorem sum_bound (g : Frame X) :
    ∃ U : ℝ, ∀ i N, ∀ x ∈ Icc X.lo X.hi,
      (X.F i N x).re + (X.FP i N x).re ≤ Real.exp (U*X.V i) := by
  obtain ⟨M,h⟩ := g.size
  refine ⟨M+1,fun i N x hx => ?_⟩
  have m : (x : ℂ) ∈ Metric.ball 0 X.R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (g.lo.trans hx.1)]
    linarith [hx.2,g.hi,g.R]
  obtain ⟨a,b⟩ := (h i N).2.2 _ m
  rw [add_mul, one_mul, Real.exp_add]
  have e : 2 ≤ Real.exp (X.V i) := by linarith [g.volume_one i,Real.add_one_le_exp (X.V i)]
  exact (add_le_add ((Complex.re_le_norm _).trans a) ((Complex.re_le_norm _).trans b)).trans
    (by rw [← mul_two]; exact mul_le_mul_of_nonneg_left e (Real.exp_pos _).le)

end VacuumShare

#print axioms VacuumShare.real_sum
#print axioms VacuumShare.raw_nonneg
#print axioms VacuumShare.balanced_ratio
#print axioms VacuumShare.sum_bound
