import ChargeLimit.FiniteRank
import Mathlib.Tactic.FinCases

/-! Five fixed samples that separate every single formula type.
They are used as the left side of a Gram pairing, independently of
the complex coefficients that are being fitted. -/
noncomputable section
namespace ChargeLimit.Monomials
open Complex

def samples {E : Type*} (P : ℂ → ℂ → ℂ → ℂ → E) : Fin 5 → E :=
  ![P 1 0 0 0, P 0 1 0 0, P 1 1 0 0, P 1 I 0 0, P 0 0 1 1]

lemma samples_apply {E D : Type*} (φ : E → D) (P : ℂ → ℂ → ℂ → ℂ → E) (i : Fin 5) :
    samples (fun z y w t => φ (P z y w t)) i = φ (samples P i) := by
  fin_cases i <;> rfl

lemma Shape.samples_zero {P : ℂ → ℂ → ℂ → ℂ → ℂ} (h : Shape P)
    (hs : ∀ i, samples P i = 0) : ∀ z y w t, P z y w t = 0 := by
  have h₀ : P 1 0 0 0 = 0 := hs 0
  have h₁ : P 0 1 0 0 = 0 := hs 1
  have h₂ : P 1 1 0 0 = 0 := hs 2
  have h₃ : P 1 I 0 0 = 0 := hs 3
  have h₄ : P 0 0 1 1 = 0 := hs 4
  cases h with
  | first a b c =>
    simp at h₀ h₁ h₄
    simp [h₀,h₁,h₄]
  | second a b c =>
    simp at h₀ h₁
    simp [h₀,h₁] at h₂
    simp [h₀,h₁,h₂]
  | mixed a b c d e =>
    simp at h₀ h₁ h₄
    simp [h₀,h₁] at h₂
    have hc := eq_neg_of_add_eq_zero_right h₂
    simp [h₀,h₁,hc] at h₃
    simp [h₀,h₁,h₃,hc,h₄]

end ChargeLimit.Monomials
