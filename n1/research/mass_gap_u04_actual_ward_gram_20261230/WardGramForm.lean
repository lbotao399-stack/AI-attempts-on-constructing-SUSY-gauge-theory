import XuGap.PhysicalCongruence
import XuGap.AlternatingRows
import XuGap.PfaffianCriterion

/-!
# The Gram matrix of equation rows

The pairing is bilinear with no conjugation. Entry (i,j) is
the contact from the last equation j with the preceding equation i.
-/

noncomputable section
open scoped Matrix
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.WardGram

variable {N k : ℕ} (A : Kernel N) (f : Rows N k)

def pair (u v : Row N) : ℂ := v ⬝ᵥ (u ᵥ* A)

def gram : Kernel k := Matrix.of f * A * (Matrix.of f)ᵀ

theorem gram_entry (i j : Fin k) : gram A f i j = pair A (f i) (f j) := by
  unfold gram pair
  rw [dotProduct_comm, Matrix.mul_apply, Matrix.mul_apply_eq_vecMul]
  rfl

theorem gram_skew (s : Skew A) : Skew (gram A f) := by
  have h : Aᵀ = -A := by ext i j; exact s i j
  have e : (gram A f)ᵀ = -gram A f := by
    unfold gram
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,h,
      Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  intro i j
  exact congrArg (fun M : Kernel k => M i j) e

theorem gram_zero (s : Skew A) (i : Fin k) : gram A f i i = 0 := by
  have h := gram_skew A f s i i
  have e : (2:ℂ) * gram A f i i = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr h
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

theorem pair_zero (s : Skew A) (u : Row N) : pair A u u = 0 := by
  have h := gram_zero A (fun _ : Fin 1 => u) s 0
  rwa [gram_entry] at h

theorem pair_shear (u w v : Row N) (c : ℂ) :
    pair A (w + c • u) v = pair A w v + c * pair A u v := by
  unfold pair
  simp only [← Matrix.vecMulLinear_apply, map_add, map_smul, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

variable [NeZero N]

def value : ℂ := orderedWord N k A (changeRows A f)

def Formula : Prop :=
  value A f ^ 2 = (gram A f).det * pfaffianOrdered N A ^ 2

theorem value_append (s : Skew A) (u v : Row N) :
    value A (appendRows f u v) = pair A u v * value A f -
      ∑ j, pair A (f j) v * value A (Function.update f j u) := by
  unfold value
  rw [change_append, contact_all _ _ s]
  have he (j : Fin k) :
      changeRows A (Function.update f j u) = Function.update (changeRows A f) j (u ᵥ* A) := by
    funext i
    by_cases h : i = j
    · subst i; simp [changeRows]
    · simp [changeRows, h]
  simp_rw [he]
  rfl

#print axioms XuGap.WardGram.pair
#print axioms XuGap.WardGram.gram
#print axioms XuGap.WardGram.gram_entry
#print axioms XuGap.WardGram.gram_skew
#print axioms XuGap.WardGram.gram_zero
#print axioms XuGap.WardGram.pair_zero
#print axioms XuGap.WardGram.pair_shear
#print axioms XuGap.WardGram.value
#print axioms XuGap.WardGram.Formula
#print axioms XuGap.WardGram.value_append

end XuGap.WardGram
