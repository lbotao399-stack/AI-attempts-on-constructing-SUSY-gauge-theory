import PairedWords.Parity

/-! Each row can mix creation and removal with arbitrary complex coefficients. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology TwistedVacuum
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

abbrev Row (Q : Type) := Letter Q → ℂ

def bare (v : Row Q) : Carrier Q := ∑ u, v u • act u.1 u.2

def leftLetter (v : Row Q) : Super Q := ∑ u, v u • first u.1 u.2

def mirrorAct (u : Letter Q) : Super Q := holePhase u.1 • secondSide (!u.1) u.2

def rightLetter (v : Row Q) : Super Q := ∑ u, conj (v u) • mirrorAct u

theorem mirrorAct_apply (u : Letter Q) (X : Carrier Q) :
    mirrorAct u X = klein Q * X * (act u.1 u.2)ᴴ := by
  rw [mirrorAct,ContinuousLinearMap.smul_apply,second_apply,smul_smul,act_star]
  have h : holePhase u.1 * holePhase (!u.1) = 1 := by
    cases u.1 <;> simp [holePhase]
  rw [h,one_smul]

theorem rightLetter_apply (v : Row Q) (X : Carrier Q) :
    rightLetter v X = klein Q * X * (bare v)ᴴ := by
  simp only [rightLetter,bare,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    mirrorAct_apply,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Complex.star_def,
    Finset.mul_sum,mul_smul_comm]

theorem leftLetter_apply (v : Row Q) (X : Carrier Q) :
    leftLetter v X = (-Complex.I) • (klein Q * bare v * X) := by
  simp only [leftLetter,bare,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    first_apply,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem bare_odd (v : Row Q) : klein Q * bare v = -(bare v * klein Q) := by
  simp only [bare,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,klein_odd,
    smul_neg,Finset.sum_neg_distrib]

#print axioms PairedWords.Row
#print axioms PairedWords.bare
#print axioms PairedWords.leftLetter
#print axioms PairedWords.mirrorAct
#print axioms PairedWords.rightLetter
#print axioms PairedWords.mirrorAct_apply
#print axioms PairedWords.rightLetter_apply
#print axioms PairedWords.leftLetter_apply
#print axioms PairedWords.bare_odd

end PairedWords
end
