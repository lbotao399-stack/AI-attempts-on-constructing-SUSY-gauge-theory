import XuGap.OriginalU05ConeMomentRecursion851
open MeasureTheory
namespace XuGap.NativeSchwartz
theorem originalU05ConePauliMoments851 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (E p h : X → ℝ) (j : ℕ)
    (hI₁ : Integrable (fun x => (E x+p x)*(E x-p x)^2*(p x)^(2*j)*(h x)^2) μ)
    (hI₂ : Integrable (fun x => (E x-p x)*(E x+p x)^2*(p x)^(2*j)*(h x)^2) μ)
    (hI₃ : Integrable (fun x => (E x)^3*(p x)^(2*j)*(h x)^2) μ)
    (hI₄ : Integrable (fun x => E x*(p x)^(2*(j+1))*(h x)^2) μ)
    (h₁ : 0 ≤ ∫ x, (E x+p x)*(E x-p x)^2*(p x)^(2*j)*(h x)^2 ∂μ)
    (h₂ : 0 ≤ ∫ x, (E x-p x)*(E x+p x)^2*(p x)^(2*j)*(h x)^2 ∂μ) :
    (∫ x, E x*(p x)^(2*(j+1))*(h x)^2 ∂μ) ≤ ∫ x, (E x)^3*(p x)^(2*j)*(h x)^2 ∂μ := by
  have he : ∀ x : X,
    (E x+p x)*(E x-p x)^2*(p x)^(2*j)*(h x)^2 +
    (E x-p x)*(E x+p x)^2*(p x)^(2*j)*(h x)^2 =
    2*((E x)^3*(p x)^(2*j)*(h x)^2-E x*(p x)^(2*(j+1))*(h x)^2) := by
    intro x
    rw [Nat.mul_add,pow_add]
    ring
  have heq : (∫ x, (E x+p x)*(E x-p x)^2*(p x)^(2*j)*(h x)^2+
    (E x-p x)*(E x+p x)^2*(p x)^(2*j)*(h x)^2 ∂μ) =
    2*((∫ x, (E x)^3*(p x)^(2*j)*(h x)^2 ∂μ) -
       ∫ x, E x*(p x)^(2*(j+1))*(h x)^2 ∂μ) := by
    simp_rw [he]
    rw [integral_const_mul,integral_sub hI₃ hI₄]
  rw [integral_add hI₁ hI₂] at heq
  linarith
#print axioms originalU05ConePauliMoments851
end XuGap.NativeSchwartz
