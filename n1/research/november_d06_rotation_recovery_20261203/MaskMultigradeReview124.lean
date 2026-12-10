import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace D06R124GradeReview
variable {E G : Type*} [DecidableEq E]

def setGrade (v : E × G) (a : E → G) : E → G :=
  fun x => if x = v.1 then v.2 else a x

def fill : List (E × G) → (E → G) → (E → G)
  | [], a => a
  | v::vs, a => setGrade v (fill vs a)

def chart (f : (E → G) → ℤ) : List (E × G) → (E → G) → ℤ
  | [], a => f a
  | v::vs, a => chart f vs a +
      chart (fun b => f (setGrade v b) - f b) vs a

theorem reconstruct (f : (E → G) → ℤ) (vs : List (E × G)) (a : E → G) :
    chart f vs a = f (fill vs a) := by
  induction vs generalizing f with
  | nil => rfl
  | cons v vs ih =>
    simp only [chart, fill, ih]
    ring

def diff (f : (E → G) → ℤ) : List (E × G) → (E → G) → ℤ
  | [], a => f a
  | v::vs, a => diff f vs (setGrade v a) - diff f vs a

theorem diff_bound (f : (E → G) → ℤ) (hf : ∀ a, |f a| ≤ 1)
    (vs : List (E × G)) (a : E → G) :
    |diff f vs a| ≤ 2 ^ vs.length := by
  induction vs generalizing a with
  | nil => simpa [diff] using hf a
  | cons v vs ih =>
    simp only [diff, List.length_cons, pow_succ]
    linarith [abs_sub (diff f vs (setGrade v a)) (diff f vs a), ih (setGrade v a), ih a]

theorem distinct_updates (v w : E × G) (h : v.1 ≠ w.1) (a : E → G) :
    setGrade v (setGrade w a) = setGrade w (setGrade v a) := by
  funext x
  by_cases hv : x = v.1
  · simp [setGrade,hv,h]
  · by_cases hw : x = w.1
    · simp [setGrade,hw,Ne.symm h]
    · simp [setGrade,hv,hw]

open Finset in
theorem conditional_cancel {S R : Type*} [CommRing R] (s : Finset S)
    (w o : S → R) (r other : R) (h : (∑ j ∈ s, w j) * r = ∑ j ∈ s, w j * o j) :
    ∑ j ∈ s, w j * (o j - r) * other = 0 := by
  calc
    _ = (∑ j ∈ s, w j * (o j - r)) * other := by rw [Finset.sum_mul]
    _ = ((∑ j ∈ s, w j * o j) - (∑ j ∈ s, w j) * r) * other := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    _ = 0 := by rw [h, sub_self, zero_mul]

#print axioms reconstruct
#print axioms diff_bound
#print axioms distinct_updates
#print axioms conditional_cancel
end D06R124GradeReview
