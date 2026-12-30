import OrderedMass.Comparisons
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A single normalization for the connected numerical scalar at all insertion orders. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Metric
variable {R A B : ℝ} {w : ℂ} {p q : ℂ → ℂ}
variable {χ : ℂ → ℂ} {C : ℝ}

def discount (q φ : ℂ → ℂ) (z : ℂ) : ℂ := Complex.exp (φ 0 - φ z) / q 0

def change (χ p : ℂ → ℂ) (z : ℂ) : ℂ := χ z * p z - χ 0 * p 0

theorem discount_zero (φ : ℂ → ℂ) (h₀ : q 0 ≠ 0) :
    discount q φ 0 * q 0 = 1 := by simp [discount, h₀]

theorem discount_regular {φ : ℂ → ℂ} (q : ℂ → ℂ) (hφ : DiffContOnCl ℂ φ (ball 0 R)) :
    DiffContOnCl ℂ (discount q φ) (ball 0 R) := by
  have hh := hφ.const_sub (φ 0)
  exact ⟨hh.differentiableOn.cexp.div_const _,hh.continuousOn.cexp.div_const _⟩

theorem change_regular (hχ : DiffContOnCl ℂ χ (ball 0 R))
    (hp : DiffContOnCl ℂ p (ball 0 R)) :
    DiffContOnCl ℂ (change χ p) (ball 0 R) :=
  (weighted_regular hχ hp).sub_const _

theorem change_empty (h₀ : χ 0 * q 0 = 1) : change χ q = departure χ q := by
  funext z
  simp only [change, departure, weighted, h₀]

theorem normalized_center (p : ℂ → ℂ) (h₀ : χ 0 * q 0 = 1) :
    χ 0 * p 0 = p 0 / q 0 := by
  have hq := (mul_ne_zero_iff.mp (h₀.trans_ne one_ne_zero)).2
  rw [eq_div_iff hq, mul_right_comm, h₀, one_mul]

theorem extract (p : ℂ → ℂ) (h₀ : χ 0 * q 0 = 1) (z : ℂ) :
    defect χ p q z = change χ p z - (χ 0 * p 0) * change χ q z := by
  simp only [defect, change, h₀, normalized_center p h₀]
  ring

theorem change_estimate (h₀ : χ 0 * q 0 = 1) (z : ℂ)
    (hc : ‖χ 0 * p 0‖ ≤ C) (ha : ‖change χ p z‖ ≤ A) (hb : ‖change χ q z‖ ≤ B) :
    ‖defect χ p q z‖ ≤ A + C * B := by
  rw [extract p h₀]
  refine (norm_sub_le _ _).trans (add_le_add ha ?_)
  rw [norm_mul]
  exact mul_le_mul hc hb (norm_nonneg _) ((norm_nonneg _).trans hc)

#print axioms OrderedMass.discount
#print axioms OrderedMass.change
#print axioms OrderedMass.discount_zero
#print axioms OrderedMass.discount_regular
#print axioms OrderedMass.change_regular
#print axioms OrderedMass.change_empty
#print axioms OrderedMass.normalized_center
#print axioms OrderedMass.extract
#print axioms OrderedMass.change_estimate

end OrderedMass
end
