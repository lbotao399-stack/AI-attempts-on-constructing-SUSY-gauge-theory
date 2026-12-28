import XuGap.PairGram

/-!
# One complete pair is a positive Gram increment

The coefficient is minus the chirality in field order. This is
where the sign in the paired occupation convention enters.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ} [NeZero n]
variable {f : Slot n → ℂ} {s : ℂ}

theorem signedChiral.factor (h : signedChiral f s) :
    ActualFiniteSU2OverlapU01.charge * pairGram (originalJ n) f =
    (-s) • exteriorPair f (XuGap.partner (originalJ n) f) := by
  rw [pairGram,rowGram,rowGram,mul_add,shear_product,shear_product,h.charge,
    h.partner.charge,partner_twice (originalJ_bar n) (originalJ_sq n)]
  ext i j
  simp only [add_apply,vecMulVec_apply,exteriorPair,sub_apply,smul_apply,Pi.smul_apply,
    Pi.neg_apply,smul_eq_mul]
  ring

theorem signedChiral.shape (h : signedChiral f s) : pairShape (pairGram (originalJ n) f) := by
  refine ⟨pairGram_real (originalJ_bar n) (originalJ_skew n) (originalJ_sq n) _,?_⟩
  rw [h.factor,transpose_smul,← smul_neg]
  congr 1
  ext i j
  simp only [transpose_apply,exteriorPair,sub_apply,neg_apply,vecMulVec_apply]
  ring

theorem signedChiral.increment {Z : Op n} (h : signedChiral f s)
    (D : Op n) (t : ℝ) :
    pairPencil ActualFiniteSU2OverlapU01.charge D (Z + t • pairGram (originalJ n) f) =
    pairPencil ActualFiniteSU2OverlapU01.charge D Z + ((t:ℂ) * -s) •
      exteriorPair (Sum.elim f f)
        (Sum.elim (XuGap.partner (originalJ n) f) (XuGap.partner (originalJ n) f)) := by
  rw [pairPencil,pairPencil,mul_add,Algebra.mul_smul_comm,h.factor]
  ext i j
  cases i <;> cases j <;>
    simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      add_apply,smul_apply,exteriorPair,sub_apply,vecMulVec_apply,Sum.elim_inl,Sum.elim_inr,
      Complex.real_smul,smul_eq_mul] <;> ring

end XuGap

#print axioms XuGap.signedChiral.factor
#print axioms XuGap.signedChiral.shape
#print axioms XuGap.signedChiral.increment
