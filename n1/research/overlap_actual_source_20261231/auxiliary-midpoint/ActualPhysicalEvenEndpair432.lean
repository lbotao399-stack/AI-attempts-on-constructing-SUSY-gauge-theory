import NativeEndcaps432

/-! Each literal physical same-chirality relative initial/mass pair has
its actual reflected opposite-letter coefficient minus the lower one.
The native two-sided CAR identity therefore yields exact paired action
on every carrier matrix, not only on the vacuum grade. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def reflectedPairGenerator (p : Bool) (i j : Q) : Super Q :=
  first p i * first p j - secondSide (!p) i * secondSide (!p) j

def lowerPairMatrix (p : Bool) (i j : Q) : Carrier Q := act p i * act p j

theorem reflected_pair_action (p : Bool) (i j : Q) (X : Carrier Q) :
    reflectedPairGenerator p i j X =
      lowerPairMatrix p i j * X + X * (lowerPairMatrix p i j)ᴴ := by
  simp only [reflectedPairGenerator,sub_apply,first_first,second_second,
    lowerPairMatrix,Matrix.conjTranspose_mul,act_star]
  cases p <;> simp [holePhase,Complex.I_mul_I,neg_smul,sub_neg_eq_add]

/-- Actual real signed sums of physical local pairs. With fixed site and
color coefficients these are the exact relative Y and signed B. -/
def physicalPairSum {J : Type} [Fintype J] (c : J→ℝ) (p : J→Bool)
    (i j : J→Q) : Super Q :=
  ∑ k, (c k : ℂ) • reflectedPairGenerator (p k) (i k) (j k)

def physicalLowerPairSum {J : Type} [Fintype J] (c : J→ℝ) (p : J→Bool)
    (i j : J→Q) : Carrier Q :=
  ∑ k, (c k : ℂ) • lowerPairMatrix (p k) (i k) (j k)

theorem physical_pair_sum_action {J : Type} [Fintype J] (c : J→ℝ)
    (p : J→Bool) (i j : J→Q) (X : Carrier Q) :
    physicalPairSum c p i j X =
      physicalLowerPairSum c p i j * X + X * (physicalLowerPairSum c p i j)ᴴ := by
  simp only [physicalPairSum,physicalLowerPairSum,sum_apply,smul_apply,
    reflected_pair_action,smul_add,Finset.sum_add_distrib,
    Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm]

end TwistedVacuum
#print axioms TwistedVacuum.reflected_pair_action
#print axioms TwistedVacuum.physical_pair_sum_action
