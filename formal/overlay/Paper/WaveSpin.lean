import Paper.Step02

/-! # Spin and color in the fermion response of November §121

Use the four explicit gamma matrices of Step 2 and the derivative of
the adjoint action of Step 1. The momentum entering D is measured in
matter units. No angular average has been taken here. -/

namespace Paper.Wave
open Matrix Complex
noncomputable section

def chiral : Matrix (Fin 4) (Fin 4) ℂ := (1/2:ℂ) • (1+gammaFive)
def direction (i : Fin 4) := I • (chiral * gamma i)

lemma chiral_square : chiral*chiral=chiral := by
  have h : gammaFive * gammaFive = 1 := YM.CF.gradingOne
  rw [chiral,smul_mul_assoc,mul_smul_comm,add_mul,one_mul,mul_add,mul_one,h]
  module

lemma chiral_star : star chiral=chiral := by
  have h : star gammaFive=gammaFive := YM.CF.gradingAdj.star_eq
  rw [chiral,star_smul,star_add,star_one,h]
  simp

lemma chiral_trace : trace chiral=2 := by
  simp [chiral,gammaFive,trace,Fin.sum_univ_four]
  norm_num

lemma commute (i j : Fin 4) :
    chiral*(gamma i*gamma j)=(gamma i*gamma j)*chiral := by
  have g (i) : gammaFive * gamma i = -(gamma i * gammaFive) := YM.CF.gradingSwap i
  have e : gammaFive*(gamma i*gamma j)=gamma i*gamma j*gammaFive := by
    rw [← mul_assoc,g,neg_mul,mul_assoc,g,mul_neg,neg_neg,mul_assoc]
  rw [chiral,smul_mul_assoc,mul_smul_comm,add_mul,one_mul,mul_add,mul_one,e]

lemma block (i j : Fin 4) :
    direction i * star (direction j) = chiral * (gamma i * gamma j) := by
  have a : star (gamma j)=gamma j := (YM.CF.gammaAdj j).star_eq
  rw [direction,direction,star_smul,star_mul,chiral_star,a,smul_mul_assoc,mul_smul_comm,
    smul_smul,Complex.star_def,conj_I,mul_neg,I_mul_I,neg_neg,one_smul,
    ← mul_assoc,mul_assoc chiral,commute,mul_assoc _ chiral,chiral_square,← commute]

lemma clifford (i j : Fin 4) :
    direction i * star (direction j) + direction j * star (direction i) =
      if i=j then chiral+chiral else 0 := by
  rw [block,block]
  by_cases h : i=j
  · subst j
    rw [if_pos rfl,show gamma i*gamma i=1 from YM.CF.gammaOne i,mul_one]
  rw [if_neg h,show gamma i*gamma j= -(gamma j*gamma i) from YM.CF.gammaSwap _ _ h,
    mul_neg,neg_add_cancel]

lemma norm_block (i j : Fin 4) :
    let B := direction i * star (direction j)
    B * star B = chiral := by
  dsimp only
  rw [star_mul,star_star,block,block,mul_assoc chiral,
    ← mul_assoc (gamma i*gamma j),← commute,mul_assoc chiral (gamma i*gamma j),
    mul_assoc (gamma i) (gamma j),← mul_assoc (gamma j),
    show gamma j*gamma j=1 from YM.CF.gammaOne j,one_mul,
    show gamma i*gamma i=1 from YM.CF.gammaOne i,mul_one,chiral_square]

end
end Paper.Wave
