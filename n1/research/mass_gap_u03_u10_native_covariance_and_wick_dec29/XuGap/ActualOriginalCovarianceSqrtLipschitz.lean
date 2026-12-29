import XuGap.ActualOriginalCovarianceSqrtEnergy
namespace XuGap
noncomputable section
open Matrix
open scoped BigOperators
variable {n:Type} [Fintype n] [DecidableEq n]
/-- The actual same-roster positive square-root change is controlled by
its literal covariance change. Frobenius squared form is used to avoid
any assumptions on commuting square roots. -/
theorem actualCovarianceSqrtLipschitz (S T C D:Matrix n n ℝ)(κ:ℝ)(hκ:0≤κ)
    (hS:S*S=C)(hT:T*T=D)
    (hSf:∀ v:n→ℝ,κ*(∑ i,(v i)^2)≤∑ i,∑ j,v i*S i j*v j)
    (hTf:∀ v:n→ℝ,κ*(∑ i,(v i)^2)≤∑ i,∑ j,v i*T i j*v j):
    4*κ^2*actualCovarianceFrob (S-T) (S-T)≤actualCovarianceFrob (C-D) (C-D):=by
  let X:=S-T
  let R:=C-D
  have h:=actualCovarianceSqrtEnergy S T X κ hSf hTf
  have hX:S*X+X*T=R:=actualCovarianceSqrtSylvester S T C D hS hT
  rw [hX] at h
  have hp(i j:n):4*κ*(X i j*R i j)-4*κ^2*(X i j*X i j)≤R i j*R i j:=by
    nlinarith [sq_nonneg (R i j-2*κ*X i j)]
  have hs:4*κ*actualCovarianceFrob X R-4*κ^2*actualCovarianceFrob X X≤actualCovarianceFrob R R:=by
    unfold actualCovarianceFrob
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>hp i j
  have hmul:=mul_le_mul_of_nonneg_left h (show 0≤4*κ by positivity)
  change 4*κ^2*actualCovarianceFrob X X≤actualCovarianceFrob R R
  linarith
#print axioms actualCovarianceSqrtLipschitz
end
end XuGap
