import XuGap.WardDeflatedColumn

/-!
# Remove a single physical column and keep zero columns harmless
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

def discard (c : Matrix I Unit ℂ) :=
  1 - ((energy c:ℂ)⁻¹ • (c * cᴴ))

def remove (c : Matrix I Unit ℂ) := discard c * A

theorem discard_star (c : Matrix I Unit ℂ) : (discard c)ᴴ = discard c := by
  rw [discard,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp

theorem discard_self (c : Matrix I Unit ℂ) : discard c * c = 0 := by
  have he : cᴴ * c = (energy c:ℂ) • (1 : Matrix Unit Unit ℂ) := by
    ext i j
    cases i; cases j
    rw [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,unit_inner]
  by_cases h : energy c = 0
  · rw [energy_zero_col c h,Matrix.mul_zero]
  have hn : (energy c:ℂ) ≠ 0 := by exact_mod_cast h
  rw [discard,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_assoc,he,
    Matrix.mul_smul,Matrix.mul_one,smul_smul,inv_mul_cancel₀ hn,one_smul,sub_self]

theorem discard_square (c : Matrix I Unit ℂ) : discard c * discard c = discard c := by
  have h : discard c * ((energy c:ℂ)⁻¹ • (c * cᴴ)) = 0 := by
    rw [Matrix.mul_smul,← Matrix.mul_assoc,discard_self,Matrix.zero_mul,smul_zero]
  calc
    _ = discard c * (1 - ((energy c:ℂ)⁻¹ • (c * cᴴ))) := rfl
    _ = discard c := by rw [Matrix.mul_sub,Matrix.mul_one,h,sub_zero]

theorem gram_removed (c : Matrix I Unit ℂ) :
    (remove A c)ᴴ * remove A c = Aᴴ * discard c * A := by
  rw [remove,Matrix.conjTranspose_mul,discard_star,← Matrix.mul_assoc,Matrix.mul_assoc Aᴴ,
    discard_square]

#print axioms XuGap.WardDeflated.discard
#print axioms XuGap.WardDeflated.remove
#print axioms XuGap.WardDeflated.discard_star
#print axioms XuGap.WardDeflated.discard_self
#print axioms XuGap.WardDeflated.discard_square
#print axioms XuGap.WardDeflated.gram_removed

end XuGap.WardDeflated
