import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic
namespace XuGap
noncomputable section
open Matrix
open scoped BigOperators
variable {n:Type} [Fintype n]
/-- Literal real finite matrix pairing on the complete retained Gaussian
roster. Used for the Sylvester comparison of its canonical square roots. -/
def actualCovarianceFrob (A B:Matrix n n ℝ):ℝ:=∑ i,∑ j,A i j*B i j
/-- Same actual covariance square roots: S(S−T)+(S−T)T=S²−T².
No commuting covariance assumption. -/
theorem actualCovarianceSqrtSylvester {n:Type} [Fintype n] [DecidableEq n]
    (S T C D:Matrix n n ℝ)(hS:S*S=C)(hT:T*T=D):
    S*(S-T)+(S-T)*T=C-D:=by
  rw [←hS,←hT]
  noncomm_ring
/-- Frobenius energy of the actual left multiplier is the sum of the
true column quadratic forms. -/
theorem actualCovarianceFrobLeft (S X:Matrix n n ℝ):
    actualCovarianceFrob X (S*X)=∑ j,∑ i,∑ k,X i j*S i k*X k j:=by
  unfold actualCovarianceFrob
  simp_rw [Matrix.mul_apply,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
/-- Frobenius energy of the actual right multiplier is the sum of the
true row quadratic forms. -/
theorem actualCovarianceFrobRight (T X:Matrix n n ℝ):
    actualCovarianceFrob X (X*T)=∑ i,∑ j,∑ k,X i j*T j k*X i k:=by
  unfold actualCovarianceFrob
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [Matrix.mul_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring
/-- Actual same-roster root lower floors bound the Sylvester energy,
without assuming S and T commute or sharing a fitted eigenbasis. -/
theorem actualCovarianceSqrtEnergy (S T X:Matrix n n ℝ)(κ:ℝ)
    (hS:∀ v:n→ℝ,κ*(∑ i,(v i)^2)≤∑ i,∑ j,v i*S i j*v j)
    (hT:∀ v:n→ℝ,κ*(∑ i,(v i)^2)≤∑ i,∑ j,v i*T i j*v j):
    2*κ*actualCovarianceFrob X X≤actualCovarianceFrob X (S*X+X*T):=by
  have h1:κ*actualCovarianceFrob X X≤actualCovarianceFrob X (S*X):=by
    rw [actualCovarianceFrobLeft]
    unfold actualCovarianceFrob
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _=>?_
    simpa [pow_two] using hS (fun i=>X i j)
  have h2:κ*actualCovarianceFrob X X≤actualCovarianceFrob X (X*T):=by
    rw [actualCovarianceFrobRight]
    unfold actualCovarianceFrob
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _=>?_
    simpa [pow_two] using hT (fun j=>X i j)
  have he:actualCovarianceFrob X (S*X+X*T)=actualCovarianceFrob X (S*X)+actualCovarianceFrob X (X*T):=by
    unfold actualCovarianceFrob
    simp [Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  rw [he]
  linarith
#print axioms actualCovarianceSqrtSylvester
#print axioms actualCovarianceFrobLeft
#print axioms actualCovarianceFrobRight
#print axioms actualCovarianceSqrtEnergy
end
end XuGap
