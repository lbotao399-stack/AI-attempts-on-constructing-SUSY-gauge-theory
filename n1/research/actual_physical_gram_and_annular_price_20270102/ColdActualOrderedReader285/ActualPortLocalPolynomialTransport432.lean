import ActualPortAuxPhysicalMassCoeffScale432
/-! Exact finite linear/quadratic coefficient transport under a fixed
linear generator matrix. Preserves the ordered noncommuting product;
only scalar finite sums are reordered. -/
namespace Paper
open Finset
noncomputable section
set_option maxHeartbeats 500000
variable {α β V:Type*}[Fintype α][Fintype β][Ring V][Algebra ℂ V]
theorem actualPortLocalLinearTransport432(L:α→ℂ)(M:α→β→ℂ)(g:β→V):
    (∑p,L p • ∑i,M p i • g i)=∑i,(∑p,L p*M p i) • g i:=by
  simp_rw [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_smul]

theorem actualPortLocalQuadraticTransport432(Q:α→α→ℂ)(M:α→β→ℂ)(g:β→V):
    (∑p,∑q,Q p q • ((∑i,M p i • g i)*(∑j,M q j • g j)))=
      ∑i,∑j,(∑p,∑q,Q p q*M p i*M q j) • (g i*g j):=by
  calc
    _=∑p,∑q,∑i,∑j,(Q p q*M p i*M q j) • (g i*g j):=by
      simp_rw [sum_mul,mul_sum,Finset.smul_sum,smul_mul_smul_comm,smul_smul]
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro q hq
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      congr 1
      ring
    _=∑p,∑i,∑q,∑j,(Q p q*M p i*M q j) • (g i*g j):=by
      apply sum_congr rfl
      intro p hp
      rw [sum_comm]
    _=∑i,∑p,∑q,∑j,(Q p q*M p i*M q j) • (g i*g j):=by rw [sum_comm]
    _=∑i,∑p,∑j,∑q,(Q p q*M p i*M q j) • (g i*g j):=by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro p hp
      rw [sum_comm]
    _=∑i,∑j,∑p,∑q,(Q p q*M p i*M q j) • (g i*g j):=by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
    _=_:=by simp_rw [←Finset.sum_smul]
end
end Paper
#print axioms Paper.actualPortLocalLinearTransport432
#print axioms Paper.actualPortLocalQuadraticTransport432
