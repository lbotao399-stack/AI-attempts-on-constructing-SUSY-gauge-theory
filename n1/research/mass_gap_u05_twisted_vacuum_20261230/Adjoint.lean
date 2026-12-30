import TwistedVacuum.SignedFlow

/-! Interchanging the arguments of the signed evolution takes adjoints. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {I Z : Type} [Fintype I]
variable [DecidableEq I] {J : Type} [Fintype J]


omit [DecidableEq I] in
theorem both_flip (P Q X : Mat I) : (both P Q X)ᴴ = both Q P Xᴴ := by
  simp only [both_apply,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem signed_flip (A : Z → Mat I) (D : J → Z → Mat I) (s : J → ℝ) (x y : Z)
    (X : Mat I) : (signed A D s x y X)ᴴ = signed A D s y x Xᴴ := by
  simp only [signed,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,Matrix.conjTranspose_add,Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul,star_trivial,both_flip]
  rw [add_comm (both 1 _ Xᴴ)]

omit [DecidableEq I] in
theorem star_power (P R : Map I) (h : ∀ X, (P X)ᴴ = R Xᴴ) (X : Mat I) (k : ℕ) :
    ((P ^ k) X)ᴴ = (R ^ k) Xᴴ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ',ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,h,ih]

theorem star_exp [Nonempty I] (P R : Map I) (h : ∀ X, (P X)ᴴ = R Xᴴ) (X : Mat I) :
    (exponential P X)ᴴ = exponential R Xᴴ := by
  let f : Map I →L[ℝ] Mat I := ContinuousLinearMap.apply ℝ (Mat I) X
  let g : Map I →L[ℝ] Mat I := ContinuousLinearMap.apply ℝ (Mat I) Xᴴ
  have hx := ((f.continuous.tendsto _).comp (exponential_limit P 0)).star
  have hy := ((g.continuous.tendsto _).comp (exponential_limit R 0))
  refine tendsto_nhds_unique (hx.congr' ?_) hy
  filter_upwards with n
  refine star_power (corrected P 0 n) (corrected R 0 n) ?_ X n
  intro W
  simp only [corrected,ContinuousLinearMap.zero_apply,Matrix.conjTranspose_zero,smul_zero,add_zero,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul,star_trivial,h]

#print axioms TwistedVacuum.both_flip
#print axioms TwistedVacuum.signed_flip
#print axioms TwistedVacuum.star_power
#print axioms TwistedVacuum.star_exp

end TwistedVacuum
end
