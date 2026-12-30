import LinkSigns

/-! The defining-representation norm controls the actual symmetric square.
Use the Euclidean operator norm throughout. -/
set_option autoImplicit false
noncomputable section
open YM YM.CF YM.CF.SU
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.Transport

def embedding : Matrix (F × F) Sheet ℂ := Matrix.of fun ij k =>
  if ij.1 = ij.2 then (if k.val = 2*ij.1.val then 1 else 0)
  else (if k.val = 1 then rt/2 else 0)

def compress (X : Op (F × F)) : Op Sheet := embeddingᴴ * X * embedding

theorem embedding_isometry : embeddingᴴ * embedding = 1 := by
  have hr : starRingEnd ℂ rt = rt := rt_star
  have h2 : starRingEnd ℂ 2 = (2:ℂ) := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [embedding,Matrix.mul_apply,Fintype.sum_prod_type,F,Fin.sum_univ_succ,
      hr,h2]
  linear_combination (1/2:ℂ)*rt_sq

theorem embedding_norm : ‖embedding‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self embedding
  rw [embedding_isometry,norm_one] at h
  nlinarith [norm_nonneg embedding]

theorem compression_norm (X : Op (F × F)) : ‖compress X‖ ≤ ‖X‖ := by
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [embedding_norm,mul_one]
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [Matrix.l2_opNorm_conjTranspose,embedding_norm,one_mul]

theorem compression_sub (X Y : Op (F × F)) :
    compress (X-Y) = compress X - compress Y := by
  rw [compress,compress,compress,Matrix.mul_sub,Matrix.sub_mul]

set_option maxHeartbeats 1500000 in
theorem symmetric_square (A : Op F) : compress (A ⊗ₖ A) = each A := by
  have hr : starRingEnd ℂ rt = rt := rt_star
  have h2 : starRingEnd ℂ 2 = (2:ℂ) := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [compress,embedding,Matrix.mul_apply,Fintype.sum_prod_type,F,Fin.sum_univ_succ,
      each,hr,h2] <;> try ring1
  linear_combination (A 0 0 * A 1 1 / 2 + A 0 1 * A 1 0 / 2)*rt_sq

set_option maxHeartbeats 1500000 in
theorem exchange (A : Op F) :
    compress (A ⊗ₖ (1 : Op F)) = compress ((1 : Op F) ⊗ₖ A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [compress,embedding,Matrix.mul_apply,Fintype.sum_prod_type,F,Fin.sum_univ_succ,
      Matrix.one_apply]
  ring

theorem tensor_bound (g : E) : ‖each (fund g) - 1‖ ≤ 2 * ‖fund g - 1‖ := by
  let A := fund g
  let X := (1 : Op F) ⊗ₖ (A - 1)
  let R := A ⊗ₖ (1 : Op F)
  have hr : R ∈ unitary (Op (F × F)) :=
    Matrix.kronecker_mem_unitary (fund_U g) (unitary _).one_mem
  have hx : ‖X‖ ≤ ‖A-1‖ := replicas_bound _
  have d : each A - 1 = compress (R*X) + compress X := by
    unfold R X
    rw [op_kron_sub, mul_sub, op_kron_mul, mul_one,one_mul,
      Matrix.one_kronecker_one, mul_one, compression_sub,exchange,compression_sub,
      symmetric_square,show compress 1 = 1 by rw [compress,Matrix.mul_one,embedding_isometry]]
    abel
  change ‖each A - 1‖ ≤ 2 * ‖A - 1‖
  rw [d,two_mul]
  apply (norm_add_le ..).trans
  apply add_le_add _ ((compression_norm X).trans hx)
  apply (compression_norm _).trans
  apply (norm_mul_le ..).trans
  rw [CStarRing.norm_of_mem_unitary hr,one_mul]
  exact hx

theorem represented_bound (g : E) : ‖(matter g).val - 1‖ ≤ 2 * ‖fund g - 1‖ := by
  have h := replicas_bound (X := Fin 1) (each (fund g) - 1)
  rw [op_kron_sub,Matrix.one_kronecker_one] at h
  exact h.trans (tensor_bound g)

#print axioms embedding_isometry
#print axioms embedding_norm
#print axioms compression_norm
#print axioms compression_sub
#print axioms symmetric_square
#print axioms exchange
#print axioms tensor_bound
#print axioms represented_bound
end Actual1655.Transport
