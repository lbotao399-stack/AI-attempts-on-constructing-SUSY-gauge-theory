import PairedWords.Rows

/-! The reflected letter acts on the right with an adjoint. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology TwistedVacuum
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def raw (w : List (Row Q)) : Carrier Q :=
  (w.map bare).prod

def onLeft (w : List (Row Q)) : Super Q :=
  (w.map leftLetter).prod

def onRight (w : List (Row Q)) : Super Q := (w.map rightLetter).prod

theorem right_action (w : List (Row Q)) (X : Carrier Q) :
    onRight w X = power Q (oddList w) * X * (raw w)ᴴ := by
  induction w with
  | nil => simp [onRight,power,oddList,raw]
  | cons u w ih =>
    change (rightLetter u * onRight w) X = power Q (!oddList w) * X * (bare u * raw w)ᴴ
    rw [ContinuousLinearMap.mul_apply,rightLetter_apply,ih,Matrix.conjTranspose_mul,← add_power]
    simp only [mul_assoc]

theorem left_action (w : List (Row Q)) (X : Carrier Q) :
    onLeft w X = conj (eta (oddList w)) • (power Q (oddList w) * raw w * X) := by
  induction w with
  | nil => simp [onLeft,oddList,power,raw,eta]
  | cons u w ih =>
    change (leftLetter u * onLeft w) X =
      conj (eta (!oddList w)) • (power Q (!oddList w) * (bare u * raw w) * X)
    rw [ContinuousLinearMap.mul_apply,ih,map_smul,leftLetter_apply,smul_smul]
    cases oddList w
    · simp [eta,power,mul_assoc]
    · simp only [eta,power,ite_true,Bool.not_true,Bool.false_eq_true,ite_false,
        Complex.conj_I, neg_mul_neg, Complex.I_mul_I, ← mul_assoc,bare_odd]
      rw [neg_mul,mul_assoc (bare u),klein_unit]
      simp

#print axioms PairedWords.raw
#print axioms PairedWords.onLeft
#print axioms PairedWords.onRight
#print axioms PairedWords.right_action
#print axioms PairedWords.left_action

end PairedWords
end
