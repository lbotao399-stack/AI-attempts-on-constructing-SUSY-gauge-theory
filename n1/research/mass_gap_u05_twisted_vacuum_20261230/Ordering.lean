import TwistedVacuum.Products

/-! Normal ordering on the reflected copy. The only contact in the drift is the trace. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def many (H : Mat Q) : Carrier Q := ∑ i, ∑ j, H i j • (act true i * act false j)

theorem many_star (H : Mat Q) (hh : star H = H) : (many H)ᴴ = many H := by
  simp only [many,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul,act_star,Bool.not_true,Bool.not_false]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : star (H j i) = H i j := congrFun (congrFun hh i) j
  rw [e]

theorem in_order (i j : Q) :
    - (act false j * act true i) =
      act true i * act false j - (if i = j then (1 : Carrier Q) else 0) := by
  have e := act_car (true,i) (false,j)
  have h : act true i * act false j + act false j * act true i =
      (if i = j then (1 : Carrier Q) else 0) := by
    by_cases he : i = j <;> simpa [contraction,he] using e
  rw [← h]
  abel

theorem cancelled (H : Mat Q) (ht : Matrix.trace H = 0) :
    (∑ i, ∑ j, H i j • (-(act false j * act true i))) = many H := by
  simp only [in_order,smul_sub,Finset.sum_sub_distrib,many]
  have eq : (∑ i, ∑ j, H i j • (if i = j then (1 : Carrier Q) else 0)) = 0 := by
    simp only [smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [← Finset.sum_smul]
    change Matrix.trace H • (1:Carrier Q) = 0
    rw [ht,zero_smul]
  rw [eq,sub_zero]

theorem resolved_right (H : Mat Q) (ht : Matrix.trace H = 0) (X : Carrier Q) :
    (∑ i, ∑ j, (-H i j) • ((secondSide true i * secondSide false j) X)) = X * many H := by
  rw [← cancelled H ht]
  simp only [second_second,holePhase,ite_true,Bool.false_eq_true,ite_false,
    neg_mul,Complex.I_mul_I,neg_neg,one_smul,neg_smul,Finset.mul_sum,
    mul_smul_comm,mul_neg,smul_neg]

theorem resolved_left (H : Mat Q) (X : Carrier Q) :
    (∑ i, ∑ j, H i j • ((first true i * first false j) X)) = many H * X := by
  simp only [first_first,many,Finset.sum_mul,smul_mul_assoc]

#print axioms TwistedVacuum.many
#print axioms TwistedVacuum.many_star
#print axioms TwistedVacuum.in_order
#print axioms TwistedVacuum.cancelled
#print axioms TwistedVacuum.resolved_right
#print axioms TwistedVacuum.resolved_left

end TwistedVacuum
end
