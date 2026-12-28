import XuGap.MonomialVacuum

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Real structure on the Wilson and overlap matrices
-/

structure SpinSwap (I : Type) where
  flip : Equiv.Perm I
  coeff : I → ℂ
  twice : ∀ i, flip (flip i) = i
  opposite : ∀ i, coeff (flip i) = -coeff i
  square : ∀ i, coeff i * coeff i = 1
  real : ∀ i, conj (coeff i) = coeff i

variable {I : Type} (J : SpinSwap I)

def SpinSwap.fixed (J : SpinSwap I) (A : Matrix I I ℂ) :=
  ∀ i j, conj (A i j) = J.coeff i * J.coeff j * A (J.flip i) (J.flip j)

variable {A B : Matrix I I ℂ}

theorem SpinSwap.fixed_zero : J.fixed 0 := by
  intro i j
  simp

theorem SpinSwap.fixed_one [DecidableEq I] : J.fixed 1 := by
  intro i j
  by_cases e : i = j
  · subst j
    simp [J.square]
  simp [Matrix.one_apply,e,J.flip.injective.ne e]

theorem SpinSwap.fixed_sum (h : J.fixed A) (k : J.fixed B) : J.fixed (A+B) := by
  intro i j
  simp only [Matrix.add_apply,map_add,h i j,k i j,mul_add]

theorem SpinSwap.fixed_sub (h : J.fixed A) (k : J.fixed B) : J.fixed (A-B) := by
  intro i j
  simp only [Matrix.sub_apply,map_sub,h i j,k i j,mul_sub]

theorem SpinSwap.fixed_smul {c : ℂ} (hc : conj c = c) (h : J.fixed A) :
    J.fixed (c • A) := by
  intro i j
  simp only [Matrix.smul_apply,smul_eq_mul,map_mul,h i j,hc]
  ring

theorem SpinSwap.fixed_neg (h : J.fixed A) : J.fixed (-A) := by
  simpa only [zero_sub] using J.fixed_sub J.fixed_zero h

theorem SpinSwap.fixed_star (h : J.fixed A) : J.fixed (star A) := by
  intro i j
  have e := congrArg (starRingEnd ℂ) (h j i)
  simp only [map_mul,J.real] at e
  rw [Matrix.star_apply,Matrix.star_apply]
  simpa only [Complex.star_def,mul_comm (J.coeff j) (J.coeff i)] using e

theorem SpinSwap.fixed_prod [Fintype I] (h : J.fixed A) (k : J.fixed B) :
    J.fixed (A*B) := by
  intro i j
  simp only [Matrix.mul_apply,map_sum,map_mul]
  conv_rhs => rw [← Equiv.sum_comp J.flip]
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [h i a,k a j]
  conv_rhs => rw [← one_mul (J.coeff i * _ * _),← J.square a]
  ring

theorem SpinSwap.fixed_pow [DecidableEq I] [Fintype I] (h : J.fixed A) (k : ℕ) :
    J.fixed (A^k) := by
  induction k with
  | zero => simpa only [pow_zero] using J.fixed_one
  | succ k ih =>
    rw [pow_succ]
    exact J.fixed_prod ih h

theorem SpinSwap.fixed_finset {α : Type} (f : α → Matrix I I ℂ)
    (s : Finset α) (h : ∀ a, J.fixed (f a)) : J.fixed (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using J.fixed_zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact J.fixed_sum (h a) ih

theorem SpinSwap.fixed_series (f : ℕ → Matrix I I ℂ)
    (hs : Summable f) (h : ∀ a, J.fixed (f a)) : J.fixed (∑' i, f i) := by
  intro i j
  apply isClosed_eq (f := fun M : Matrix I I ℂ => conj (M i j))
    (g := fun M => J.coeff i * J.coeff j * M (J.flip i) (J.flip j))
    (Complex.continuous_conj.comp (by fun_prop : Continuous fun M : Matrix I I ℂ => M i j))
    (by fun_prop) |>.mem_of_tendsto hs.hasSum
  exact Filter.Eventually.of_forall fun t => J.fixed_finset f t h i j

#print axioms XuGap.OriginalMeasure.SpinSwap.fixed_zero
#print axioms XuGap.OriginalMeasure.SpinSwap.fixed_one
#print axioms XuGap.OriginalMeasure.SpinSwap.fixed_sum
#print axioms XuGap.OriginalMeasure.SpinSwap.fixed_sub
#print axioms XuGap.OriginalMeasure.SpinSwap.fixed_smul
#print axioms XuGap.OriginalMeasure.SpinSwap.fixed_neg
#print axioms XuGap.OriginalMeasure.SpinSwap.fixed_star
#print axioms XuGap.OriginalMeasure.SpinSwap.fixed_prod
#print axioms XuGap.OriginalMeasure.SpinSwap.fixed_pow
#print axioms XuGap.OriginalMeasure.SpinSwap.fixed_finset
#print axioms XuGap.OriginalMeasure.SpinSwap.fixed_series

end XuGap.OriginalMeasure
