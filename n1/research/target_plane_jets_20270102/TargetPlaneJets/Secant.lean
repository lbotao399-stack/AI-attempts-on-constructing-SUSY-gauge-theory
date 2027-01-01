import Mathlib

/-! A continuous operator-valued secant suffices for full real differentiability. The removable exponential slope is smooth even when its argument vanishes. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
def expQuot : ℂ → ℂ := dslope Complex.exp 0

theorem quotient_zero : expQuot 0 = 1 := by
  rw [expQuot,dslope_same,Complex.deriv_exp,Complex.exp_zero]

theorem quotient_mul (z : ℂ) : z * expQuot z = Complex.exp z - 1 := by
  simpa [expQuot,smul_eq_mul] using sub_smul_dslope Complex.exp 0 z

theorem quotient_smooth : ContDiff ℝ ∞ expQuot := by
  have q : Differentiable ℂ expQuot :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (c:=0) Filter.univ_mem).mpr
      Complex.differentiable_exp.differentiableOn)
  exact (q.contDiff (n:=∞)).restrict_scalars ℝ

theorem operator_derivative {U H : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : U → H) (p : U) (S : U → U →L[ℝ] H)
    (s : ContinuousAt S 0) (e : ∀ h, f (p+h) - f p = S h h) :
    HasFDerivAt f (S 0) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε v => ?_
  filter_upwards [s.eventually (Metric.ball_mem_nhds _ v)] with h hh
  change ‖f (p+h) - f p - S 0 h‖ ≤ ε * ‖h‖
  have m : ‖S h - S 0‖ < ε := by rw [← dist_eq_norm]; exact hh
  rw [e,← _root_.sub_apply]
  exact ((S h-S 0).le_opNorm h).trans (mul_le_mul_of_nonneg_right m.le (norm_nonneg _))

end
end TargetPlaneJets

#print axioms TargetPlaneJets.expQuot
#print axioms TargetPlaneJets.quotient_zero
#print axioms TargetPlaneJets.quotient_mul
#print axioms TargetPlaneJets.quotient_smooth
#print axioms TargetPlaneJets.operator_derivative
