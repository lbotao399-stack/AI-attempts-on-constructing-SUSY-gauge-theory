import XuGap.WardGramMixed
import XuGap.WardGramIdentity

/-!
# Relative estimates for arbitrary factorizations of the contact matrix

Both families of lengths can be chosen after seeing the exact
configuration and the whole source array. Even a singular kernel is
allowed for the equation form.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.WardGram

variable {N k : ℕ} [NeZero N] (A : Kernel N) (f : Rows N k)
variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

theorem factor (e : Even N) (s : Skew A)
    (X Y : Matrix (Fin k) J ℂ) (h : gram A f = X * Yᵀ) :
    ‖value A f‖ ≤ ‖pfaffianOrdered N A‖ *
      ∏ i, Real.sqrt (len (X i) * len (Y i)) := by
  have hu : ∀ i, 0 ≤ len (X i) * len (Y i) :=
    fun i => mul_nonneg (len_nonneg _) (len_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  have hv := equation_square A e s k f
  unfold Formula at hv
  rw [← norm_pow, hv, h, norm_mul, norm_pow, mul_pow, ← Finset.prod_pow]
  simp only [Real.sq_sqrt (hu _)]
  rw [Finset.prod_mul_distrib,mul_comm]
  exact mul_le_mul_of_nonneg_left (mixed X Y) (sq_nonneg _)

theorem equation_bound (e : Even N) (s : Skew A) :
    ‖value A f‖ ≤ ‖pfaffianOrdered N A‖ *
      ∏ i, Real.sqrt (len (changeRows A f i) * len (f i)) := by
  apply factor A f e s (Matrix.of (changeRows A f)) (Matrix.of f)
  rw [order_change]
  rfl

#print axioms XuGap.WardGram.factor
#print axioms XuGap.WardGram.equation_bound

end XuGap.WardGram
