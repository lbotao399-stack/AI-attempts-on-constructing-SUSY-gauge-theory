import XuGap.WardDefectScale
import XuGap.WardDefectOutput

/-!
# After output projection all kernel directions are bulk directions
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram
namespace XuGap.WardDefect

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix J J ℂ) (X Y : Matrix I J ℂ)

theorem last_vanish {K : Type*} (B : Matrix J K ℂ) (C : Matrix I K ℂ)
    (h : (Yᵀ)ᴴ * liftRows (Yᵀ)ᴴ = 1)
    (e : output Y * A * B + Yᵀ * C = 0) : C = 0 := by
  have he := congrArg (fun Z => readback Y * Z) e
  dsimp only at he
  rwa [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,left_output _ h,
    Matrix.zero_mul,Matrix.zero_mul,zero_add,← Matrix.mul_assoc,left_read _ h,
    Matrix.one_mul,Matrix.mul_zero] at he

def alone (I : Type*) (P : Matrix J J ℂ) :=
  Matrix.fromBlocks P (0 : Matrix J I ℂ) (0 : Matrix I J ℂ) (0 : Matrix I I ℂ)

theorem only_bulk (h : (Yᵀ)ᴴ * liftRows (Yᵀ)ᴴ = 1)
    (B : Matrix (J ⊕ I) (J ⊕ I) ℂ) (hs : Bᴴ = B)
    (hz : pad (output Y * A) X Y * B = 0) :
    B = alone I B.toBlocks₁₁ := by
  rw [← Matrix.fromBlocks_toBlocks B,pad,Matrix.fromBlocks_multiply] at hz
  have h₁ := congrArg Matrix.toBlocks₁₁ hz
  have h₂ := congrArg Matrix.toBlocks₁₂ hz
  rw [Matrix.toBlocks_fromBlocks₁₁] at h₁
  rw [Matrix.toBlocks_fromBlocks₁₂] at h₂
  have e := last_vanish A Y _ _ h h₁
  have f := last_vanish A Y _ _ h h₂
  have t := congrArg Matrix.toBlocks₁₂ hs
  rw [← Matrix.fromBlocks_toBlocks B, Matrix.fromBlocks_conjTranspose,
    Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₁₂,e,
    Matrix.conjTranspose_zero] at t
  calc
    B = _ := (Matrix.fromBlocks_toBlocks B).symm
    _ = _ := by rw [e,f,← t]; rfl

variable [Nonempty J]

theorem reduced (h : (Yᵀ)ᴴ * liftRows (Yᵀ)ᴴ = 1) :
    ∃ P : Matrix J J ℂ, Pᴴ = P ∧ P * P = P ∧ X * P = 0 ∧ output Y * A * P = 0 ∧
      nullSpace (pad (output Y * A) X Y) = alone I P := by
  let G := pad (output Y * A) X Y
  let P := (nullSpace G).toBlocks₁₁
  have he : nullSpace G = alone I P :=
    only_bulk A X Y h _ (null_star _) (null_right G)
  have hs := null_star G
  have hp := null_square G
  have hz := null_right G
  rw [he,alone,Matrix.fromBlocks_conjTranspose] at hs
  rw [he,alone,Matrix.fromBlocks_multiply] at hp
  rw [he,alone] at hz
  unfold G pad at hz
  rw [Matrix.fromBlocks_multiply] at hz
  refine ⟨P,?_,?_,?_,?_,he⟩
  · exact congrArg Matrix.toBlocks₁₁ hs
  · simpa using congrArg Matrix.toBlocks₁₁ hp
  · simpa using congrArg Matrix.toBlocks₂₁ hz
  · simpa using congrArg Matrix.toBlocks₁₁ hz

#print axioms XuGap.WardDefect.last_vanish
#print axioms XuGap.WardDefect.alone
#print axioms XuGap.WardDefect.only_bulk
#print axioms XuGap.WardDefect.reduced

end XuGap.WardDefect
