import TargetScheduleSuffix.Explicit
import TargetScheduleSuffix.Register

/-! Read the bare curve and the scalar on the same fitted history. The startup correction applies only to the terminal coupling. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
attribute [local instance] History.ng History.space History.conj
variable {n : ℕ} (A : History n)
open Paper.Step14DependentScalarRead

def bareCurve (κ : ℝ) (z : ℂ) : ℂ := terminal A z - 2 * κ

def scalarCurve (z : ℂ) : ℂ := extracted A.R (fit A z) 0

theorem bare_real (κ : ℝ) {t : ℝ} (ht : domain A t) : (bareCurve A κ t).im = 0 := by
  simp [bareCurve,terminal,real_fit A ht]

theorem bare_re (κ : ℝ) (t : ℝ) :
    (bareCurve A κ t).re = (terminal A t).re - 2 * κ := by
  simp [bareCurve]

theorem bare_hol (κ : ℝ) {R : ℝ} (small : R ≤ A.r 0 / 8) :
    DifferentiableOn ℂ (bareCurve A κ) (Metric.ball 0 R) := by
  have e : DifferentiableOn ℂ (fit A) (Metric.ball 0 R) :=
    (actual_holomorphic A.localStep A.price).mono (Metric.ball_subset_ball small)
  exact (differentiableOn_pi.mp e (Fin.last n)).sub_const _

theorem scalar_hol (h : ScalarSource A.localStep) {R : ℝ} (small : R ≤ A.r 0 / 8) :
    DifferentiableOn ℂ (scalarCurve A) (Metric.ball 0 R) :=
  (extracted_fit A.localStep A.price h 0).mono (Metric.ball_subset_ball small)

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.bareCurve
#print axioms TargetScheduleSuffix.scalarCurve
#print axioms TargetScheduleSuffix.bare_real
#print axioms TargetScheduleSuffix.bare_re
#print axioms TargetScheduleSuffix.bare_hol
#print axioms TargetScheduleSuffix.scalar_hol
