import XuGap.ActualOriginalCovarianceSqrtEnergy
namespace XuGap
noncomputable section
open Matrix
open scoped BigOperators
variable {n:Type} [Fintype n]
/-- The same positive root Sylvester inverse estimate also applies to
any fixed ordered derivative of the actual square root. The RHS can
carry lower-order Leibniz terms but no inverse of the covariance change. -/
theorem actualCovarianceSylvesterBound (S T X R:Matrix n n ℝ)(κ:ℝ)(hκ:0≤κ)
    (hX:S*X+X*T=R)
    (hSf:∀ v:n→ℝ,κ*(∑ i,(v i)^2)≤∑ i,∑ j,v i*S i j*v j)
    (hTf:∀ v:n→ℝ,κ*(∑ i,(v i)^2)≤∑ i,∑ j,v i*T i j*v j):
    4*κ^2*actualCovarianceFrob X X≤actualCovarianceFrob R R:=by
  have h:=actualCovarianceSqrtEnergy S T X κ hSf hTf
  rw [hX] at h
  have hp(i j:n):4*κ*(X i j*R i j)-4*κ^2*(X i j*X i j)≤R i j*R i j:=by
    nlinarith [sq_nonneg (R i j-2*κ*X i j)]
  have hs:4*κ*actualCovarianceFrob X R-4*κ^2*actualCovarianceFrob X X≤actualCovarianceFrob R R:=by
    unfold actualCovarianceFrob
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>hp i j
  have hmul:=mul_le_mul_of_nonneg_left h (show 0≤4*κ by positivity)
  linarith
#print axioms actualCovarianceSylvesterBound
end
end XuGap
