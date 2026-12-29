import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

/-!
# Degree recursion for an undivided fermion measure

The identity only uses pair insertion, the degree count and the
coefficient at the top. It does not require a determinant or a
lower bound on the nonzero singular values.
-/

noncomputable section
namespace XuGap.Measured

structure PairLaw (I K E : Type*) [Fintype I] where
  dimension : ℕ
  valid : K → Prop
  homogeneous : ℕ → E → Prop
  entry : K → I → ℂ
  put : I → E → E
  read : K → E → ℂ
  raise : ∀ {k x}, homogeneous k x → ∀ i, homogeneous (k+2) (put i x)
  commute : ∀ i j x, put i (put j x) = put j (put i x)
  top : ∀ {k x}, homogeneous k x → k = dimension → ∀ A B, read A x = read B x
  above : ∀ {k x}, homogeneous k x → dimension < k → ∀ A, read A x = 0
  restore : ∀ {k x}, homogeneous k x → ∀ {A}, valid A →
    (∑ i, entry A i * read A (put i x)) = ((dimension:ℂ) - k) * read A x

end XuGap.Measured
namespace XuGap.Measured.PairLaw

open Finset
variable {I K E : Type*} [Fintype I] (P : PairLaw I K E)

def variation (A B : K) (x : E) : ℂ := (∑ i, P.entry B i * P.read A (P.put i x)) / 2

theorem top_constant {k : ℕ} {x : E} (h : P.homogeneous k x) (hk : P.dimension ≤ k)
    (A B : K) : P.read A x = P.read B x := by
  rcases eq_or_lt_of_le hk with t | t
  · exact P.top h t.symm A B
  · rw [P.above h t A,P.above h t B]

theorem no_variation {k : ℕ} {x : E} (h : P.homogeneous k x) (hk : P.dimension ≤ k)
    (A B : K) : P.variation A B x = 0 := by
  have hz (i : I) := P.above (P.raise h i) (by omega) A
  simp only [variation,hz,mul_zero,sum_const_zero,zero_div]

theorem restore_varied {k : ℕ} {x : E} (h : P.homogeneous k x)
    {A : K} (ha : P.valid A) (B : K) :
    (∑ i, P.entry A i * P.variation A B (P.put i x)) =
      ((P.dimension:ℂ) - (k+2:ℕ)) * P.variation A B x := by
  unfold variation
  simp only [← mul_div_assoc,← sum_div,mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm,← P.restore (P.raise h j) ha,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [P.commute j i,mul_left_comm]

theorem derivative_count {k : ℕ} {x : E} (h : P.homogeneous k x)
    {A : K} (ha : P.valid A) (B : K) :
    (∑ i, (P.entry B i * P.read A (P.put i x) +
      P.entry A i * P.variation A B (P.put i x))) =
      ((P.dimension:ℂ) - k) * P.variation A B x := by
  rw [sum_add_distrib,P.restore_varied h ha]
  simp only [variation,Nat.cast_add,Nat.cast_ofNat]
  ring

#print axioms XuGap.Measured.PairLaw
#print axioms XuGap.Measured.PairLaw.variation
#print axioms XuGap.Measured.PairLaw.top_constant
#print axioms XuGap.Measured.PairLaw.no_variation
#print axioms XuGap.Measured.PairLaw.restore_varied
#print axioms XuGap.Measured.PairLaw.derivative_count

end XuGap.Measured.PairLaw
