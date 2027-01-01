import ActualPortOrientedSeaPf432
/-! Undivided finite mixed Gaussian Fourier identity with exact actual
CAR sign. Top coefficient of left annihilation vanishes; the native
finite pair operator has the literal take/coupleRow commutator. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n]
set_option maxHeartbeats 800000

abbrev actualPortPairPolyTerm432(C:Op n)(k:ℕ):FC n:=((k.factorial:ℂ)⁻¹)•coupl C^k

theorem actualPortRowHighZero432(C:Op n)(i:n):coupleRow C i*actualPortPairPolyTerm432 C (Fintype.card n)=0:=by
  rw [Matrix.mul_smul]
  suffices h:coupleRow C i*coupl C^Fintype.card n=0 by rw [h,smul_zero]
  apply op_columns
  intro s
  rw [act_zero,act_mul]
  exact ((powers_hi (basis_degree s) C _).rowD C i).too_big (by omega)

theorem actualPortTakeTermSucc432(C:Op n)(hC:Cᵀ= -C)(i:n)(k:ℕ):
    takeF i*actualPortPairPolyTerm432 C (k+1)=
      coupleRow C i*actualPortPairPolyTerm432 C k+actualPortPairPolyTerm432 C (k+1)*takeF i:=by
  unfold actualPortPairPolyTerm432
  rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,pair_pullPow hC i k,smul_add,smul_smul]
  congr 1
  have hcoef:((Nat.factorial (k+1):ℂ)⁻¹)*(k+1:ℂ)=(Nat.factorial k:ℂ)⁻¹:=by
    rw [Nat.factorial_succ];push_cast
    have hn:((k:ℂ)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero k
    rw [mul_inv,mul_comm ((k:ℂ)+1)⁻¹,mul_assoc,inv_mul_cancel₀ hn,mul_one]
  rw [hcoef]

theorem actualPortTakePairPoly432(C:Op n)(hC:Cᵀ= -C)(i:n):
    takeF i*actualPortPairPolyOperator432 C=actualPortPairPolyOperator432 C*takeF i+coupleRow C i*actualPortPairPolyOperator432 C:=by
  apply sub_eq_zero.mp
  rw [sub_add_eq_sub_sub]
  unfold actualPortPairPolyOperator432
  simp only [mul_sum,sum_mul]
  rw [←Finset.sum_sub_distrib,Finset.sum_range_succ' (fun k=>takeF i*actualPortPairPolyTerm432 C k-actualPortPairPolyTerm432 C k*takeF i)]
  have hz:takeF i*actualPortPairPolyTerm432 C 0-actualPortPairPolyTerm432 C 0*takeF i=0:=by simp [actualPortPairPolyTerm432]
  rw [hz,add_zero]
  simp_rw [actualPortTakeTermSucc432 C hC i,add_sub_cancel_right]
  rw [Finset.sum_range_succ,actualPortRowHighZero432,add_zero,sub_self]

theorem actualPortRowPairPolyCommute432(C:Op n)(i:n):Commute (coupleRow C i) (actualPortPairPolyOperator432 C):=by
  unfold actualPortPairPolyOperator432
  refine Commute.sum_right _ _ _ (fun k _=>?_)
  exact ((show Commute (coupleRow C i) (coupl C) from (row_comm i C).symm).pow_right k).smul_right _

def actualPortPairPolyTop432(C:Op n)(w:Wave n):ℂ:=(acts (actualPortPairPolyOperator432 C) w).ofLp univ

theorem actualPortRowTopTake432(C:Op n)(hC:Cᵀ= -C)(i:n)(w:Wave n):
    actualPortPairPolyTop432 C (acts (coupleRow C i) w)=-actualPortPairPolyTop432 C (acts (takeF i) w):=by
  have h: (acts (takeF i) (acts (actualPortPairPolyOperator432 C) w)).ofLp univ=0:=by rw [take_row,if_pos (mem_univ i)]
  rw [←act_mul,actualPortTakePairPoly432 C hC i,act_add,WithLp.ofLp_add,Pi.add_apply,act_mul,
    (actualPortRowPairPolyCommute432 C i).eq,act_mul] at h
  exact eq_neg_of_add_eq_zero_right h

section Fourier
variable {m:Type*}[Fintype m][LinearOrder m][LinearOrder (m⊕m)]

def actualPortCarFourierKernel432(J:Op m):Op (m⊕m):=fromBlocks 0 (-J) (-J) 0

theorem actualPortCarFourierKernelSkew432(J:Op m)(hJ:Jᵀ= -J):
    (actualPortCarFourierKernel432 J)ᵀ= -(actualPortCarFourierKernel432 J):=by
  unfold actualPortCarFourierKernel432
  rw [fromBlocks_transpose,fromBlocks_neg,transpose_zero,transpose_neg,hJ,neg_neg,neg_zero]

theorem actualPortCarFourierRow432(J:Op m)(r:m):
    coupleRow (actualPortCarFourierKernel432 J) (Sum.inr r)= -∑q,J r q • put (Sum.inl q : m⊕m):=by
  unfold coupleRow actualPortCarFourierKernel432
  simp [Fintype.sum_sum_type,Matrix.neg_apply,neg_smul,Finset.sum_neg_distrib]

theorem actualPortCarFourierPut432(J:Op m)(s:Finset m)(hSq:J*J= -cutM s)(q:m)(hq:q∈s):
    (put (Sum.inl q : m⊕m):FC (m⊕m))=∑r,J q r • coupleRow (actualPortCarFourierKernel432 J) (Sum.inr r):=by
  simp only [actualPortCarFourierRow432,smul_neg,←Finset.sum_neg_distrib,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_smul,←Matrix.mul_apply,hSq,Matrix.neg_apply,neg_smul,Finset.sum_neg_distrib,neg_neg,cutM,Matrix.diagonal_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp [hq,eq_comm]

theorem actualPortCarFourierTransfer432(J:Op m)(s:Finset m)(hJ:Jᵀ= -J)(hSq:J*J= -cutM s)
    (q:m)(hq:q∈s)(w:Wave (m⊕m)):
    actualPortPairPolyTop432 (actualPortCarFourierKernel432 J) (acts (put (Sum.inl q : m⊕m)) w)=
      -∑r,J q r*actualPortPairPolyTop432 (actualPortCarFourierKernel432 J) (acts (takeF (Sum.inr r : m⊕m)) w):=by
  let K:=actualPortCarFourierKernel432 J
  let T:Wave (m⊕m)→ₗ[ℂ]ℂ:={
    toFun:=actualPortPairPolyTop432 K
    map_add':=fun x y=>by unfold actualPortPairPolyTop432;rw [map_add];rfl
    map_smul':=fun c x=>by unfold actualPortPairPolyTop432;rw [map_smul];rfl }
  rw [actualPortCarFourierPut432 J s hSq q hq,act_sum]
  simp_rw [act_smul]
  change T (∑r,J q r • acts (coupleRow K (Sum.inr r)) w)=_
  rw [map_sum]
  simp_rw [map_smul,smul_eq_mul]
  change (∑r,J q r*actualPortPairPolyTop432 K (acts (coupleRow K (Sum.inr r)) w))=_
  calc
    _=∑r,J q r*(-actualPortPairPolyTop432 K (acts (takeF (Sum.inr r:m⊕m)) w)):=by
      apply Finset.sum_congr rfl
      intro r hr
      exact congrArg (fun z:ℂ => J q r*z) (actualPortRowTopTake432 K (actualPortCarFourierKernelSkew432 J hJ) (Sum.inr r) w)
    _=_:=by simp only [mul_neg,Finset.sum_neg_distrib,K]
end Fourier
end
end Paper
#print axioms Paper.actualPortTakePairPoly432
#print axioms Paper.actualPortRowTopTake432
#print axioms Paper.actualPortCarFourierTransfer432
