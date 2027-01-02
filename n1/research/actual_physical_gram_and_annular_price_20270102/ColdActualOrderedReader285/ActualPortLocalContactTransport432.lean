import ActualPortAuxPhysicalMassCoeffScale432
/-! Exact finite contact contraction under the literal local ordered
coefficient transform. No commutation of exterior factors; this is
only the scalar C(q,p) contraction. -/
namespace Paper
open Matrix Finset
noncomputable section
set_option maxHeartbeats 700000
variable {n:Type*}[Fintype n][DecidableEq n]
theorem actualPortLocalContactTransport432(Q M C:Matrix n n ℂ):
    (∑i,∑j,(∑p,∑q,Q p q*M p i*M q j)*C j i)=
      ∑p,∑q,Q p q*(M*C*Mᵀ) q p:=by
  calc
    _=∑i,∑j,∑p,∑q,Q p q*M p i*M q j*C j i:=by simp_rw [Finset.sum_mul]
    _=∑i,∑p,∑j,∑q,Q p q*M p i*M q j*C j i:=by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
    _=∑p,∑i,∑j,∑q,Q p q*M p i*M q j*C j i:=by rw [sum_comm]
    _=∑p,∑i,∑q,∑j,Q p q*M p i*M q j*C j i:=by
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
    _=∑p,∑q,∑i,∑j,Q p q*M p i*M q j*C j i:=by
      apply sum_congr rfl
      intro p hp
      rw [sum_comm]
    _=_:=by
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro q hq
      rw [Matrix.mul_apply,Finset.mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,Matrix.transpose_apply]
      apply sum_congr rfl
      intro j hj
      ring
end
end Paper
#print axioms Paper.actualPortLocalContactTransport432
