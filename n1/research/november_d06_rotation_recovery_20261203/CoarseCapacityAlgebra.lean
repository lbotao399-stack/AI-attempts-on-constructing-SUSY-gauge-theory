import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite algebra for the coarse-skeleton capacity witness. Analytic
Hessian bounds, gauge fibers and continuum estimates are not formalized here. -/
open scoped BigOperators
namespace D06.Round76

theorem shift_square {ι : Type*} [Fintype ι] (A : ι → ℝ) (e : ι ≃ ι) :
    ∑ x, (A (e x)-A x)^2 =
      2*(∑ x, A x^2)-2*(∑ x, A (e x)*A x) := by
  calc
    _ = ∑ x, (A (e x)^2 + A x^2 - 2*(A (e x)*A x)) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [e.sum_comp (fun x => A x^2)]
      ring

theorem periodic_hessian {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → ℝ) (K : κ → ℝ) (e : κ → (ι ≃ ι)) :
    (∑ h, K h*(∑ x, A (e h x)*A x)) =
    (∑ h, K h)*(∑ x, A x^2) -
      (∑ h, K h*(∑ x, (A (e h x)-A x)^2))/2 := by
  simp_rw [shift_square]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ h, K h * (2 * ∑ x, A x ^ 2)) =
      2 * (∑ h, K h) * (∑ x, A x^2) := by
    rw [← Finset.sum_mul]
    ring
  have h2 : (∑ h, K h * (2 * ∑ x, A (e h x) * A x)) =
      2 * ∑ h, K h*(∑ x, A (e h x) * A x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    ring
  rw [h1,h2]
  ring

theorem mask_difference (m₁ m₂ f₁ f₂ : ℝ) :
    m₂*f₂-m₁*f₁ = m₂*(f₂-f₁)+(m₂-m₁)*f₁ := by ring

theorem square_split (u v : ℝ) : (u+v)^2 ≤ 2*u^2+2*v^2 := by
  nlinarith [sq_nonneg (u-v)]

theorem mask_gradient_bound (m₁ m₂ f₁ f₂ : ℝ) (hm : |m₂|≤1) :
    (m₂*f₂-m₁*f₁)^2 ≤ 2*(f₂-f₁)^2+2*((m₂-m₁)*f₁)^2 := by
  rw [mask_difference]
  have hh : m₂^2 ≤ 1 := by
    have hh' := (abs_le.mp hm)
    nlinarith [mul_nonneg (show 0≤1-m₂ by linarith) (show 0≤1+m₂ by linarith)]
  have hmul := mul_le_mul_of_nonneg_right hh (sq_nonneg (f₂-f₁))
  calc
    _ ≤ 2*(m₂*(f₂-f₁))^2+2*((m₂-m₁)*f₁)^2 := square_split _ _
    _ ≤ _ := by simpa only [mul_pow,one_mul] using
         add_le_add (mul_le_mul_of_nonneg_left hmul (by norm_num : (0:ℝ)≤2)) le_rfl

theorem path_cauchy {ι : Type*} (s : Finset ι) (d : ι → ℝ) :
    (∑ i ∈ s, d i)^2 ≤ (s.card:ℝ)*(∑ i ∈ s, d i^2) := by
  classical
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, one_pow] using
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) d)

theorem wilson_dispersion (m u₁ u₂ u₃ u₄ : ℝ) :
    (m+u₁+u₂+u₃+u₄)^2+
      ((2*u₁-u₁^2)+(2*u₂-u₂^2)+(2*u₃-u₃^2)+(2*u₄-u₄^2)) =
    m^2+2*(1+m)*(u₁+u₂+u₃+u₄)+
      2*(u₁*u₂+u₁*u₃+u₁*u₄+u₂*u₃+u₂*u₄+u₃*u₄) := by ring

theorem capacity_ratio (β N L : ℝ) (hβ : β ≠ 0) (hN : N ≠ 0) (hL : L ≠ 0) :
    β^8*(1/N^2+1/L^3)/(β/L^2) =
      β^7*(L^2/N^2+1/L) := by
  field_simp [hβ,hN,hL]

theorem symmetric_hessian {ι : Type*} [Fintype ι] (A : ι → ℝ)
    (H : ι → ι → ℝ) (hs : ∀ x y, H x y = H y x) :
    (∑ x, ∑ y, H x y * A x * A y) =
      (∑ x, (∑ y, H x y) * A x^2) -
      (∑ x, ∑ y, H x y * (A x - A y)^2)/2 := by
  classical
  have z : (∑ x, ∑ y, H x y * A y^2) = ∑ x, ∑ y, H x y * A x^2 := by
    calc
      _ = ∑ y, ∑ x, H x y * A y^2 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        rw [hs]
  have w : (∑ x, ∑ y, H x y * (A x-A y)^2) =
      (∑ x, ∑ y, H x y * A x^2) +
      (∑ x, ∑ y, H x y * A y^2) -
      (2 * ∑ x, ∑ y, H x y * A x * A y) := by
    calc
      _ = ∑ x, ∑ y, (H x y * A x^2 + H x y * A y^2 - 2*(H x y * A x * A y)) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = _ := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [w, z]
  simp_rw [Finset.sum_mul]
  ring

#print axioms symmetric_hessian
#print axioms shift_square
#print axioms periodic_hessian
#print axioms mask_difference
#print axioms square_split
#print axioms mask_gradient_bound
#print axioms path_cauchy
#print axioms wilson_dispersion
#print axioms capacity_ratio
end D06.Round76
