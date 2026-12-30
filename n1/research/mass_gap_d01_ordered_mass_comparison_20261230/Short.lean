import OrderedMass.Defect

/-! A separate estimate at twice the physical mass, after removal of the constant vacuum. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Metric
variable {R A B : ℝ} {w : ℂ} {p q : ℂ → ℂ}
variable {χ : ℂ → ℂ}

def departure (χ q : ℂ → ℂ) (w : ℂ) : ℂ := weighted χ q w - 1

structure Short (A : ℝ) (χ p q : ℂ → ℂ) : Prop where
  normal : weighted χ q 0 = 1
  vacuum : Cap 2 (1/2) (departure χ q)
  insertion : Cap 2 A (defect χ p q)

theorem Short.lower (h : Short A χ p q) : 1 / 2 ≤ ‖weighted χ q 1‖ := by
  have hh := h.vacuum.slope le_rfl
  have hn := norm_sub_norm_le (1 : ℂ) (weighted χ q 1)
  simp only [departure, h.normal, sub_self, sub_zero] at hh
  rw [norm_sub_rev, norm_one] at hn
  linarith

theorem Short.nonzero (h : Short A χ p q) : q 0 ≠ 0 ∧ q 1 ≠ 0 := by
  have h₀ : χ 0 * q 0 = 1 := h.normal
  have h₁ : χ 1 * q 1 ≠ 0 := norm_pos_iff.mp <| lt_of_lt_of_le (by norm_num) h.lower
  exact ⟨(mul_ne_zero_iff.mp (h₀.trans_ne one_ne_zero)).2, (mul_ne_zero_iff.mp h₁).2⟩

theorem Short.step (h : Short A χ p q) : ‖p 1 / q 1 - p 0 / q 0‖ ≤ 2 * A := by
  refine (unweight h.lower).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have h₀ : defect χ p q 0 = 0 := by
    simp only [defect, div_mul_cancel₀ _ h.nonzero.1, sub_self, mul_zero]
  simpa only [h₀, sub_zero, show (2:ℝ) / 2 = 1 by norm_num, one_mul] using
    h.insertion.slope le_rfl

def CircleTest (A : ℝ) (p q : ℂ → ℂ) : Prop :=
  (∃ χ, Short A χ p q) ∨ ∃ χ R B C, Envelope R C B χ p q ∧ 2 ≤ R ∧ 4 * B ≤ R ∧
    2 * (C / R) ≤ A

theorem CircleTest.step (h : CircleTest A p q) : ‖p 1 / q 1 - p 0 / q 0‖ ≤ 2 * A := by
  rcases h with ⟨χ,h⟩ | ⟨χ,R,B,C,h,hR,hB,hA⟩
  · exact h.step
  · linarith [h.step hR hB]

#print axioms OrderedMass.departure
#print axioms OrderedMass.Short
#print axioms OrderedMass.Short.lower
#print axioms OrderedMass.Short.nonzero
#print axioms OrderedMass.Short.step
#print axioms OrderedMass.CircleTest
#print axioms OrderedMass.CircleTest.step

end OrderedMass
end
