import TwistedVacuum.Scalar

/-! Factorize onsite exponentials into a left exponential and the adjoint on the right. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

omit [Nonempty I] in
theorem both_power (P Q X : Mat I) (m : ℕ) :
    (both P Q ^ m) X = both (P ^ m) (Q ^ m) X := by
  induction m with
  | zero => simp [both_apply]
  | succ m ih =>
    rw [pow_succ',pow_succ',pow_succ',ContinuousLinearMap.mul_apply,ih,combine]

omit [Nonempty I] in
theorem Euler_pair (A B : Mat I) (n : ℕ) :
    corrected (both A 1 + both 1 B) (both A B) n =
      both (corrected A 0 n) (corrected B 0 n) := by
  ext1 X
  simp only [corrected,smul_zero,add_zero,completed_pair,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply]

theorem separate (A B X : Mat I) :
    exponential (both A 1 + both 1 B) X = both (exponential A) (exponential B) X := by
  let f : Map I →L[ℝ] Mat I := ContinuousLinearMap.apply ℝ (Mat I) X
  have hl := (f.continuous.tendsto _).comp
    (exponential_limit (both A 1 + both 1 B) (both A B))
  have hr := ((exponential_limit A 0).mul_const X).mul
    ((exponential_limit B 0).star)
  refine tendsto_nhds_unique (hl.congr' ?_) hr
  filter_upwards with n
  change (corrected (both A 1 + both 1 B) (both A B) n ^ n) X =
    both (corrected A 0 n ^ n) (corrected B 0 n ^ n) X
  rw [Euler_pair,both_power]

theorem paired_action (T : Mat I →L[ℂ] Mat I) (A : Mat I)
    (h : ∀ X, T X = A * X + X * Aᴴ) (r : ℝ) (X : Mat I) :
    exponential (r • T) X = both (exponential (r • A)) (exponential (r • A)) X := by
  rw [← separate]
  apply compare_exp
  intro Y
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,h,
    both_apply,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,star_trivial,
    mul_one,one_mul,mul_smul_comm,smul_mul_assoc,smul_add]

#print axioms TwistedVacuum.both_power
#print axioms TwistedVacuum.Euler_pair
#print axioms TwistedVacuum.separate
#print axioms TwistedVacuum.paired_action

end TwistedVacuum
end
