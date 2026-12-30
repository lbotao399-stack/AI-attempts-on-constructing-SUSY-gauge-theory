import TwistedVacuum.Flow

/-! Changing the scalar ring of the operator leaves the actual exponential action unchanged. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

omit [DecidableEq I] [Nonempty I] in
theorem compare_iterates (C : Mat I →L[ℂ] Mat I) (R : Map I) (h : ∀ X, C X = R X)
    (m : ℕ) (X : Mat I) : (C ^ m) X = (R ^ m) X := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',pow_succ',ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,ih,h]

theorem compare_exp (C : Mat I →L[ℂ] Mat I) (R : Map I) (h : ∀ X, C X = R X)
    (X : Mat I) : exponential C X = exponential R X := by
  let f : (Mat I →L[ℂ] Mat I) →L[ℂ] Mat I := ContinuousLinearMap.apply ℂ (Mat I) X
  let g : Map I →L[ℝ] Mat I := ContinuousLinearMap.apply ℝ (Mat I) X
  have hc := (f.continuous.tendsto _).comp (exponential_limit C 0)
  have hr := (g.continuous.tendsto _).comp (exponential_limit R 0)
  refine tendsto_nhds_unique (hc.congr' ?_) hr
  filter_upwards with n
  refine compare_iterates (corrected C 0 n) (corrected R 0 n) ?_ n X
  intro Y
  simp only [corrected,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.zero_apply,h]

#print axioms TwistedVacuum.compare_iterates
#print axioms TwistedVacuum.compare_exp

end TwistedVacuum
end
