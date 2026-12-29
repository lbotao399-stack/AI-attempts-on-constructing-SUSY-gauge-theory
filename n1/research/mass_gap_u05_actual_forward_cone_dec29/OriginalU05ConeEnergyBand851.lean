import XuGap.OriginalU05ConeMomentRecursion851
open Filter MeasureTheory
namespace XuGap.NativeSchwartz
theorem originalU05ConeEnergyBand851 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (E p : X → ℝ) (c C : ℝ)
    (hp : Measurable p) (hpn : ∀ x, 0 ≤ p x) (hc : 0 < c) (hC : c ≤ C)
    (hE : ∀ᵐ x ∂μ, c ≤ E x ∧ E x ≤ C)
    (hI₀ : ∀ j : ℕ, Integrable (fun x => p x^(2*j)) μ)
    (hI₁ : ∀ j : ℕ, Integrable (fun x => E x*p x^(2*j)) μ)
    (hI₃ : ∀ j : ℕ, Integrable (fun x => (E x)^3*p x^(2*j)) μ)
    (hRec : ∀ j : ℕ, (∫ x, E x*p x^(2*(j+1)) ∂μ) ≤ ∫ x, (E x)^3*p x^(2*j) ∂μ) :
    ∀ᵐ x ∂μ, p x ≤ C := by
  let K := ∫ x, E x ∂μ
  have hCp : 0 < C := hc.trans_le hC
  have hr (j : ℕ) : (∫ x, E x*p x^(2*(j+1)) ∂μ) ≤ C^2*(∫ x, E x*p x^(2*j) ∂μ) := by
    have hm : ∀ᵐ x ∂μ, (E x)^3*p x^(2*j) ≤ C^2*(E x*p x^(2*j)) := by
      filter_upwards [hE] with x hx
      have hEx : 0 ≤ E x := hc.le.trans hx.1
      have hsq : (E x)^2 ≤ C^2 := pow_le_pow_left₀ hEx hx.2 2
      calc
        _ = (E x)^2*(E x*p x^(2*j)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsq (mul_nonneg hEx (pow_nonneg (hpn x) _))
    have hi := integral_mono_ae (hI₃ j) ((hI₁ j).const_mul (C^2)) hm
    rw [integral_const_mul] at hi
    exact (hRec j).trans hi
  have hMom₁ (j : ℕ) : (∫ x, E x*p x^(2*j) ∂μ) ≤ K*C^(2*j) := by
    induction j with
    | zero => simp [K]
    | succ j ih =>
      calc
        _ ≤ C^2*(∫ x, E x*p x^(2*j) ∂μ) := hr j
        _ ≤ C^2*(K*C^(2*j)) := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
        _ = K*C^(2*(j+1)) := by rw [Nat.mul_add,pow_add]; ring
  have hMom₀ (j : ℕ) : (∫ x, p x^(2*j) ∂μ) ≤ (K/c)*C^(2*j) := by
    have hm : ∀ᵐ x ∂μ, c*p x^(2*j) ≤ E x*p x^(2*j) := by
      filter_upwards [hE] with x hx
      exact mul_le_mul_of_nonneg_right hx.1 (pow_nonneg (hpn x) _)
    have h := integral_mono_ae ((hI₀ j).const_mul c) (hI₁ j) hm
    rw [integral_const_mul] at h
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hc).2
    calc
      _ = c*(∫ x, p x^(2*j) ∂μ) := by ring
      _ ≤ _ := h.trans (hMom₁ j)
  exact originalU05ConePowerSupport851 μ p C (K/c) hp hpn hCp (fun j => ⟨hI₀ j,hMom₀ j⟩)
#print axioms originalU05ConeEnergyBand851
end XuGap.NativeSchwartz
