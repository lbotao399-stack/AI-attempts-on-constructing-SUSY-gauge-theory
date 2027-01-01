import TargetScheduleSuffix.RealScalar

/-! Both partition functions can be evaluated on the same bare curve with one scalar. This step needs no analytic logarithm of either partition function. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
attribute [local instance] History.ng History.space History.conj
variable {n : ℕ} (A : History n)
open Paper.Step14DependentScalarRead

def compensated (κ : ℝ) (Z : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (-scalarCurve A z) * Z (bareCurve A κ z)

theorem compensated_real (κ : ℝ) (Z : ℂ → ℂ) (q : ℝ → ℝ)
    (literal : ∀ b : ℝ, Z b = q b) (r : RealSteps A) {t : ℝ} (h : domain A t) :
    compensated A κ Z t =
      ((Real.exp (-(scalarCurve A t).re) * q (bareCurve A κ t).re : ℝ) : ℂ) := by
  have b := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (bare_real A κ h))
  have u := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (scalar_real A r h))
  rw [compensated,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,u,← literal,b]

theorem compensated_hol (κ : ℝ) (Z : ℂ → ℂ) (entire : Differentiable ℂ Z)
    (h : ScalarSource A.localStep) {R : ℝ} (small : R ≤ A.r 0 / 8) :
    DifferentiableOn ℂ (compensated A κ Z) (Metric.ball 0 R) :=
  (scalar_hol A h small).neg.cexp.mul (entire.comp_differentiableOn (bare_hol A κ small))

theorem compensated_norm (κ : ℝ) (Z : ℂ → ℂ) (z : ℂ) (b : ℝ) :
    ‖compensated A κ Z z‖ ≤ Real.exp b ↔
      ‖Z (bareCurve A κ z)‖ ≤ Real.exp (b + (scalarCurve A z).re) := by
  rw [compensated, norm_mul,Complex.norm_exp,Complex.neg_re,Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _),Real.exp_add,mul_comm]

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.compensated
#print axioms TargetScheduleSuffix.compensated_real
#print axioms TargetScheduleSuffix.compensated_hol
#print axioms TargetScheduleSuffix.compensated_norm
