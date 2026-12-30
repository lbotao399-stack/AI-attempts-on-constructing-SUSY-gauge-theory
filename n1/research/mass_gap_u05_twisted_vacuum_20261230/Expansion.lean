import TwistedVacuum.Emission
import TwistedVacuum.Vectors

/-! Move the finite color and spin sums past the two one-particle indices. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable {J : Type} [Fintype J]

omit [DecidableEq Q] in
theorem resolve_gram (s : J → ℝ) (v : J → Q → ℂ) (B : Q → Q → Carrier Q) :
    (∑ i, ∑ j, gramEntry s v i j • B i j) =
    ∑ l, s l • ∑ i, ∑ j, (v l i * conj (v l j)) • B i j := by
  simp only [gramEntry,Finset.sum_smul,Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun l : J => fun i : Q =>
    ∑ j, s l • (v l i * conj (v l j)) • B i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_assoc,mul_smul,Complex.coe_smul]

theorem resolved_creation (s : J → ℝ) (v : J → Q → ℂ) (X : Carrier Q) :
    (∑ i, ∑ j, (-gramEntry s v i j) • ((first true i * secondSide false j) X)) =
      ∑ l, s l • both (emit true (v l)) (emit true (v l)) X := by
  simp only [first_second,holePhase,Bool.false_eq_true,ite_false,Complex.I_mul_I,
    neg_smul,one_smul,smul_neg,neg_neg,emit_create]
  exact resolve_gram s v (fun i j => act true i * X * act false j)

theorem resolved_removal (s : J → ℝ) (v : J → Q → ℂ) (X : Carrier Q) :
    (∑ i, ∑ j, (-gramEntry s v i j) • ((secondSide true i * first false j) X)) =
      ∑ l, s l • both (emit false (v l)) (emit false (v l)) X := by
  simp only [second_first,holePhase,ite_true,mul_neg,Complex.I_mul_I,
    neg_smul,one_smul,smul_neg,neg_neg,emit_remove]
  exact resolve_gram s v (fun i j => act false j * X * act true i)

#print axioms TwistedVacuum.resolve_gram
#print axioms TwistedVacuum.resolved_creation
#print axioms TwistedVacuum.resolved_removal

end TwistedVacuum
end
