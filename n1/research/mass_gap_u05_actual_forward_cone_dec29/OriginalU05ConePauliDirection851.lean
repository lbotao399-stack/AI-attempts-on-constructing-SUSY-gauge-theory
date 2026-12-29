import XuGap.OriginalU05ConeOneDirection851
import XuGap.OriginalU05ConeZeroPauli851
import XuGap.OriginalU05ConePauliMoments851
open Set Filter MeasureTheory Polynomial
namespace XuGap.NativeSchwartz
theorem originalU05ConePauliDirection851 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (E p : X → ℝ)
    (hEm : Measurable E) (hpm : Measurable p) (hEn : ∀ x, 0 ≤ E x)
    (hI₀ : ∀ j : ℕ, Integrable (fun x => p x^(2*j)) μ)
    (hI₁ : ∀ j : ℕ, Integrable (fun x => E x*p x^(2*j)) μ)
    (hI₃ : ∀ j : ℕ, Integrable (fun x => (E x)^3*p x^(2*j)) μ)
    (hRows : ∀ (j : ℕ) (P : ℝ[X]),
      let h := fun x => P.eval (Real.exp (-E x))
      Integrable (fun x => (E x+p x)*(E x-p x)^2*(p x)^(2*j)*(h x)^2) μ ∧
      Integrable (fun x => (E x-p x)*(E x+p x)^2*(p x)^(2*j)*(h x)^2) μ ∧
      Integrable (fun x => (E x)^3*(p x)^(2*j)*(h x)^2) μ ∧
      Integrable (fun x => E x*(p x)^(2*(j+1))*(h x)^2) μ ∧
      (0 ≤ ∫ x, (E x+p x)*(E x-p x)^2*(p x)^(2*j)*(h x)^2 ∂μ) ∧
      (0 ≤ ∫ x, (E x-p x)*(E x+p x)^2*(p x)^(2*j)*(h x)^2 ∂μ))
    (hZeroI : ∀ s t : ℝ, Integrable (fun x => (E x+s*p x)*(1+t*p x)^2) μ)
    (hZeroMom : Integrable (fun x => p x^2) (μ.restrict {x | E x=0}))
    (hZeroRows : ∀ (s t : ℝ), (s=1 ∨ s= -1) → (t=1 ∨ t= -1) →
      ∀ P : ℝ[X], 0 ≤ ∫ x, (E x+s*p x)*(1+t*p x)^2*(P.eval (Real.exp (-E x)))^2 ∂μ) :
    ∀ᵐ x ∂μ, |p x| ≤ E x := by
  have hz := originalU05ConeZeroPauli851 μ E p hEm hEn hZeroI hZeroMom hZeroRows
  have hPoly (j : ℕ) (P : ℝ[X]) : 0 ≤ ∫ x,
      ((E x)^3*p x^(2*j)-E x*p x^(2*(j+1)))*(P.eval (Real.exp (-E x)))^2 ∂μ := by
    let h := fun x => P.eval (Real.exp (-E x))
    obtain ⟨hI₁,hI₂,hI₃,hI₄,h₁,h₂⟩ := hRows j P
    have hM := originalU05ConePauliMoments851 μ E p h j hI₁ hI₂ hI₃ hI₄ h₁ h₂
    change 0 ≤ ∫ x, ((E x)^3*p x^(2*j)-E x*p x^(2*(j+1)))*(h x)^2 ∂μ
    simp_rw [sub_mul]
    rw [integral_sub hI₃ hI₄,sub_nonneg]
    exact hM
  exact originalU05ConeOneDirection851 μ E p hEm hpm hEn hI₀ hI₁ hI₃ hPoly hz
#print axioms originalU05ConePauliDirection851
end XuGap.NativeSchwartz
