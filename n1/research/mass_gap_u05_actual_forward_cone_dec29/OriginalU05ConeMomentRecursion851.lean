import XuGap.OriginalU05ConePowerSupport851
open Filter MeasureTheory
namespace XuGap.NativeSchwartz
theorem originalU05ConeMomentRecursion851 {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (p : X → ℝ) (C : ℝ)
    (hp : Measurable p) (hpn : ∀ x, 0 ≤ p x) (hC : 0 < C)
    (hI : ∀ j : ℕ, Integrable (fun x => p x^(2*j)) ν)
    (hRec : ∀ j : ℕ, (∫ x, p x^(2*(j+1)) ∂ν) ≤ C^2*(∫ x, p x^(2*j) ∂ν)) :
    ∀ᵐ x ∂ν, p x ≤ C := by
  let K := (∫ x, p x^(2*0) ∂ν)
  have hMom : ∀ j : ℕ, (∫ x, p x^(2*j) ∂ν) ≤ K*C^(2*j) := by
    intro j
    induction j with
    | zero => simp [K]
    | succ j ih =>
      calc
        _ ≤ C^2*(∫ x, p x^(2*j) ∂ν) := hRec j
        _ ≤ C^2*(K*C^(2*j)) := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
        _ = K*C^(2*(j+1)) := by rw [Nat.mul_add,pow_add]; ring
  exact originalU05ConePowerSupport851 ν p C K hp hpn hC (fun j => ⟨hI j,hMom j⟩)
theorem originalU05ConeZeroEnergy851 {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (p : X → ℝ)
    (hI₁ : Integrable (fun x => p x*(1+p x)^2) ν)
    (hI₂ : Integrable (fun x => p x*(1-p x)^2) ν)
    (hI : Integrable (fun x => p x^2) ν)
    (hplus : (∫ x, p x*(1+p x)^2 ∂ν) = 0)
    (hminus : (∫ x, p x*(1-p x)^2 ∂ν) = 0) :
    ∀ᵐ x ∂ν, p x = 0 := by
  have he : (∫ x, (p x*(1+p x)^2-p x*(1-p x)^2) ∂ν) = 0 := by
    rw [integral_sub hI₁ hI₂,hplus,hminus,sub_zero]
  simp_rw [show ∀ x : X, p x*(1+p x)^2-p x*(1-p x)^2 = 4*(p x^2) by intro x;ring,
    integral_const_mul] at he
  have hz : (∫ x, p x^2 ∂ν) = 0 := by linarith
  have ha := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hI).mp hz
  filter_upwards [ha] with x hx
  have hh : p x^2=0 := hx
  nlinarith
#print axioms originalU05ConeMomentRecursion851
#print axioms originalU05ConeZeroEnergy851
end XuGap.NativeSchwartz
