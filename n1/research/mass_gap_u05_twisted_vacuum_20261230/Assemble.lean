import TwistedVacuum.TwoSides

/-! A sitewise left and right action sums to a single two-sided action. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem assemble {P S C : Type} [Fintype P] [Fintype S] [Fintype C]
    (e : Bool × P ≃ S) (T : S → C → Super Q) (A : P → C → Carrier Q)
    (X : Carrier Q) (h : ∀ p c, T (e (false,p)) c X = A p c * X)
    (k : ∀ p c, T (e (true,p)) c X = X * (A p c)ᴴ) :
    (∑ s, ∑ c, T s c) X = (∑ p, ∑ c, A p c) * X + X * (∑ p, ∑ c, A p c)ᴴ := by
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    Matrix.conjTranspose_sum,Finset.sum_mul,Finset.mul_sum,h,k]
  rw [add_comm]

#print axioms TwistedVacuum.assemble

end TwistedVacuum
end
