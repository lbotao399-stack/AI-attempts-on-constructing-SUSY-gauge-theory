import PairedWords.Action
import TwistedVacuum.Sandwich

/-! One row of a mixed product, with independent parities on the two sides. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology TwistedVacuum
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def line (r : State Q) (w : List (Row Q)) : Carrier Q :=
  (conj (eta (oddList w)) * component r (oddList w)) • raw w

theorem row_pair (r s : State Q) (v w : List (Row Q)) (X : Carrier Q) :
    eta (oddList w) * onRight w (onLeft v X) r s =
      both (line r v) (line r w) X r s := by
  rw [left_action,map_smul,right_action,Matrix.smul_apply,smul_eq_mul]
  simp only [mul_assoc,power_row,line,both_apply,Matrix.conjTranspose_smul,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,← Complex.star_def,
    star_mul',star_star]
  simp only [Complex.star_def,component_conj]
  ring

#print axioms PairedWords.line
#print axioms PairedWords.row_pair

end PairedWords
end
