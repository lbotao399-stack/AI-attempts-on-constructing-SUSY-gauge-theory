import PairedWords.Row

/-! Sum the two sides independently before evaluating the kernel. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology TwistedVacuum
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]
variable {J K : Type} [Fintype J] [Fintype K]

def lines (r : State Q) (c : J → ℂ) (w : J → List (Row Q)) : Carrier Q :=
  ∑ j, c j • line r (w j)

def reflected (c : J → ℂ) (w : J → List (Row Q)) : Super Q :=
  ∑ j, conj (c j) • (eta (oddList (w j)) • onRight (w j))

def direct (c : J → ℂ) (w : J → List (Row Q)) : Super Q :=
  ∑ j, c j • onLeft (w j)

theorem row_sum (r s : State Q) (c : J → ℂ) (w : J → List (Row Q))
    (d : K → ℂ) (v : K → List (Row Q)) (X : Carrier Q) :
    reflected c w (direct d v X) r s = both (lines r d v) (lines r c w) X r s := by
  simp only [reflected,direct,lines,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,map_sum,map_smul,Finset.smul_sum,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,both_apply,Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul,Complex.star_def,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have e := row_pair r s (v k) (w j) X
  rw [both_apply] at e
  rw [← e]
  ring

#print axioms PairedWords.lines
#print axioms PairedWords.reflected
#print axioms PairedWords.direct
#print axioms PairedWords.row_sum

end PairedWords
end
