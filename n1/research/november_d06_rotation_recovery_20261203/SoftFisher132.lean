import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open scoped BigOperators
namespace D06R132SoftFisher

/-- A dimension-free finite Gram-dual inequality. The functions sᵢ need
not be independent or orthogonal. The hypothesis is an operator Gram
upper bound, not a lower bound on any eigenvalue. -/
theorem weightedGramDual {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w h : ι → ℝ) (s : κ → ι → ℝ) (K : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hK : 0 ≤ K)
    (hG : ∀ a : κ → ℝ,
      (∑ x, w x * (∑ i, a i * s i x)^2) ≤ K * ∑ i, (a i)^2) :
    (∑ i, (∑ x, w x * h x * s i x)^2) ≤ K * ∑ x, w x * (h x)^2 := by
  let a : κ → ℝ := fun i => ∑ x, w x * h x * s i x
  let H : ℝ := ∑ x, w x * (h x)^2
  let A : ℝ := ∑ i, (a i)^2
  let b : ι → ℝ := fun x => ∑ i, a i * s i x
  let B : ℝ := ∑ x, w x * (b x)^2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH : 0 ≤ H := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  have hB : B ≤ K*A := hG a
  have heq : (∑ x, w x * h x * b x) = A := by
    dsimp [b, A]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [sq]
    calc
      (∑ x, w x * h x * (a i * s i x)) =
          ∑ x, a i * (w x * h x * s i x) := by
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ = a i * a i := by rw [← Finset.mul_sum]
  have hprod (x : ι) :
      (Real.sqrt (w x) * h x) * (Real.sqrt (w x) * b x) =
       w x * h x * b x := by
    have hh : Real.sqrt (w x) ^ 2 = w x := Real.sq_sqrt (hw x)
    linear_combination h x * b x * hh
  have hsquare (u : ι → ℝ) (x : ι) :
      (Real.sqrt (w x) * u x)^2 = w x * (u x)^2 := by
    rw [mul_pow, Real.sq_sqrt (hw x)]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
    (fun x => Real.sqrt (w x) * h x) (fun x => Real.sqrt (w x) * b x)
  simp only [hprod, hsquare, heq] at hCS
  change A^2 ≤ H*B at hCS
  rcases eq_or_lt_of_le hA with hzero | hpos
  · change A ≤ K*H
    rw [← hzero]
    exact mul_nonneg hK hH
  have hle : A^2 ≤ (K*H)*A :=
    hCS.trans (by calc
      H*B ≤ H*(K*A) := mul_le_mul_of_nonneg_left hB hH
      _ = (K*H)*A := by ring)
  change A ≤ K*H
  apply le_of_not_gt
  intro hbad
  have := mul_lt_mul_of_pos_right hbad hpos
  nlinarith

/-- Mean-zero tests pair just as well with a centered function. -/
theorem centerPairing {ι : Type*} [Fintype ι] (w h s : ι → ℝ)
    (m : ℝ) (hz : ∑ x, w x * s x = 0) :
    (∑ x, w x * (h x-m) * s x) = ∑ x, w x * h x * s x := by
  calc
    (∑ x, w x * (h x-m) * s x) =
        (∑ x, w x * h x * s x) - ∑ x, m * (w x * s x) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = _ := by rw [← Finset.mul_sum, hz, mul_zero, sub_zero]

/-- The Gram bound also controls the full vector of response errors for
two scores, not one error per test direction. -/
theorem responseError {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w f g : ι → ℝ) (s : κ → ι → ℝ) (K : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hK : 0 ≤ K)
    (hG : ∀ a : κ → ℝ,
      (∑ x, w x * (∑ i, a i * s i x)^2) ≤ K * ∑ i, (a i)^2) :
    (∑ i, ((∑ x, w x * f x * s i x) -
       (∑ x, w x * g x * s i x))^2) ≤ K * ∑ x, w x * (f x-g x)^2 := by
  have hh := weightedGramDual w (fun x => f x-g x) s K hw hK hG
  have he (i : κ) : (∑ x, w x * (f x-g x) * s i x) =
      (∑ x, w x * f x * s i x) - (∑ x, w x * g x * s i x) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  simpa only [he] using hh

#print axioms weightedGramDual
#print axioms centerPairing
#print axioms responseError
end D06R132SoftFisher
