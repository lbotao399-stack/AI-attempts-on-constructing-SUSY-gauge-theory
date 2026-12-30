import XuGap.WardGramBorder

/-!
# A nonsingular extension with the prescribed upper block

The second half of the space allows a singular first block. No
nondegeneracy or lower singular bound on that block is needed.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.OriginalMeasure
namespace XuGap.WardContact

variable {I : Type} [DecidableEq I] [Fintype I] (B : Matrix I I ℂ)

def double := Matrix.fromBlocks B (1 : Matrix I I ℂ) (-1 : Matrix I I ℂ) 0

theorem double_unit : IsUnit (double B) := by
  let G := Matrix.fromBlocks (0 : Matrix I I ℂ) (-1) 1 B
  have he : double B * G = 1 := by
    unfold double G
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero,Matrix.zero_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_neg,
      Matrix.neg_mul,neg_zero,neg_neg,zero_add,add_zero,neg_add_cancel]
    exact Matrix.fromBlocks_one
  exact Matrix.exists_right_inverse_iff_isUnit.mp ⟨G,he⟩

theorem double_skew (h : Bᵀ = -B) : (double B)ᵀ = - double B := by
  rw [double,Matrix.fromBlocks_transpose,Matrix.fromBlocks_neg,h]
  simp

def liftFirst (v : I → ℂ) : I ⊕ I → ℂ := Sum.elim v 0

theorem double_pair (u v : I → ℂ) :
    liftFirst u ⬝ᵥ (liftFirst v ᵥ* double B) = u ⬝ᵥ (v ᵥ* B) := by
  rw [double,Matrix.vecMul_fromBlocks,dotProduct,Fintype.sum_sum_type]
  have e : liftFirst v ∘ Sum.inr = 0 := rfl
  have f : liftFirst v ∘ Sum.inl = v := rfl
  simp [e,f,liftFirst,dotProduct]

#print axioms XuGap.WardContact.double
#print axioms XuGap.WardContact.double_unit
#print axioms XuGap.WardContact.double_skew
#print axioms XuGap.WardContact.liftFirst
#print axioms XuGap.WardContact.double_pair

end XuGap.WardContact
