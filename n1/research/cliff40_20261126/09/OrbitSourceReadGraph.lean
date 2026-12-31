import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace Cliff40.OrbitSourceReadGraph
open Finset
open scoped BigOperators
variable {α β γ Ω ι : Type*}

/-- A fine Haar site's parent is in BOTH complete reads whenever it is
    shared. Disjoint complete coarse reads therefore imply disjoint Haar reads. -/
theorem disjoint_haar_of_parent {α β : Type*} [DecidableEq α] [DecidableEq β]
    (parent : α → β) (S T : Finset α) (Y Z : Finset β)
    (hS : ∀ s ∈ S, parent s ∈ Y) (hT : ∀ t ∈ T, parent t ∈ Z)
    (hYZ : Disjoint Y Z) : Disjoint S T := by
  exact Finset.disjoint_left.mpr fun h hs ht => Finset.disjoint_left.mp hYZ (hS h hs) (hT h ht)

/-- Orbit averaging costs no physical source-radius inflation when a
    uniform coefficient-sup bound already holds on the WHOLE orbit.
    Finite probability version; Haar/Bochner analogue is analytic. -/
theorem average_coefficient_bound [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (f : Ω → ι → ℂ) (R b : ι → ℝ)
    (hp : ∀ h, 0 ≤ p h) (ht : ∑ h, p h = 1)
    (hR : ∀ a, 0 ≤ R a) (hf : ∀ h a, ‖f h a‖ ≤ b a) :
    ∑ a, R a * ‖∑ h, (p h : ℂ) * f h a‖ ≤ ∑ a, R a * b a := by
  apply Finset.sum_le_sum
  intro a ha
  apply mul_le_mul_of_nonneg_left _ (hR a)
  calc
    _ ≤ ∑ h, ‖(p h : ℂ) * f h a‖ := norm_sum_le _ _
    _ = ∑ h, p h * ‖f h a‖ := by simp [Complex.norm_mul, Complex.norm_real, abs_of_nonneg, hp]
    _ ≤ ∑ h, p h * b a := Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hf h a) (hp h)
    _ = b a := by rw [← Finset.sum_mul, ht, one_mul]

section Convolution
variable [Fintype α] [Fintype β]

/-- Row of supported kernel followed by a local row-source alphabet. -/
theorem shift_row (K : α → β → ℝ) (F : β → ℝ) (A C : ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hF : ∀ j, F j ≤ C) (hC : 0 ≤ C)
    (hrow : ∀ i, ∑ j, K i j ≤ A) (i : α) :
    ∑ j, K i j * F j ≤ A * C := by
  calc
    _ ≤ ∑ j, K i j * C := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hF j) (hK i j)
    _ = (∑ j, K i j) * C := by rw [Finset.sum_mul]
    _ ≤ A * C := mul_le_mul_of_nonneg_right (hrow i) hC

/-- Coarse-root cost of a shift is the sum of the kernel-hit and source-leg-hit terms;
    the second requires the COLUMN not the row bound. -/
theorem shift_hit (K Khit : α → β → ℝ) (F Fhit : β → ℝ)
    (C Acol B D : ℝ) (hKhit : ∀ i j, 0 ≤ Khit i j)
    (hF : ∀ j, F j ≤ C) (hC : 0 ≤ C) (hFhit : ∀ j, 0 ≤ Fhit j)
    (hcol : ∀ j, ∑ i, K i j ≤ Acol) (hAcol : 0 ≤ Acol)
    (hB : ∑ i, ∑ j, Khit i j ≤ B) (hD : ∑ j, Fhit j ≤ D) :
    (∑ i, ∑ j, (Khit i j * F j + K i j * Fhit j)) ≤ B*C+Acol*D := by
  simp only [Finset.sum_add_distrib]
  apply add_le_add
  · calc
      _ ≤ ∑ i, ∑ j, Khit i j * C := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hF j) (hKhit i j)
      _ = (∑ i, ∑ j, Khit i j) * C := by simp_rw [Finset.sum_mul]
      _ ≤ B*C := mul_le_mul_of_nonneg_right hB hC
  · rw [Finset.sum_comm]
    calc
      _ = ∑ j, (∑ i, K i j) * Fhit j := by simp_rw [Finset.sum_mul]
      _ ≤ ∑ j, Acol * Fhit j := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (hFhit j)
      _ = Acol * (∑ j, Fhit j) := by rw [Finset.mul_sum]
      _ ≤ Acol*D := mul_le_mul_of_nonneg_left hD hAcol

/-- Kernel-hit part of a two-source contact. -/
theorem contact_kernel_hit (Khit : α → β → ℝ) (F : α → ℝ) (G : β → ℝ)
    (A C B : ℝ) (hK : ∀ i j, 0 ≤ Khit i j)
    (hF0 : ∀ i, 0 ≤ F i) (hF : ∀ i, F i ≤ A)
    (hG : ∀ j, G j ≤ C) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hB : ∑ i, ∑ j, Khit i j ≤ B) :
    (∑ i, ∑ j, F i * Khit i j * G j) ≤ A*C*B := by
  calc
    _ ≤ ∑ i, ∑ j, A * Khit i j * C := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact (mul_le_mul_of_nonneg_left (hG j) (mul_nonneg (hF0 i) (hK i j))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hF i) (hK i j)) hC)
    _ = A*C*(∑ i, ∑ j, Khit i j) := by
      calc
        _ = ∑ i, ∑ j, (A*C)*Khit i j := by
          apply Finset.sum_congr rfl; intro i hi
          apply Finset.sum_congr rfl; intro j hj; ring
        _ = _ := by simp only [Finset.mul_sum]
    _ ≤ A*C*B := mul_le_mul_of_nonneg_left hB (mul_nonneg hA hC)

/-- Left leg hit of a two-source contact; right follows by transpose. -/
theorem contact_left_hit (K : α → β → ℝ) (Fhit : α → ℝ) (G : β → ℝ)
    (A C D : ℝ) (hK : ∀ i j, 0≤K i j) (hF : ∀ i, 0≤Fhit i)
    (hG : ∀ j, G j≤C) (hC : 0≤C) (hA : 0≤A)
    (hrow : ∀ i, ∑ j, K i j≤A) (hD : ∑ i, Fhit i≤D) :
    (∑ i, ∑ j, Fhit i*K i j*G j) ≤ D*A*C := by
  calc
    _ = ∑ i, Fhit i * (∑ j, K i j*G j) := by simp_rw [mul_assoc, Finset.mul_sum]
    _ ≤ ∑ i, Fhit i * (A*C) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (shift_row K G A C hK hG hC hrow i) (hF i)
    _ = (∑ i, Fhit i) * (A*C) := by rw [Finset.sum_mul]
    _ ≤ D*A*C := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hD (mul_nonneg hA hC)
end Convolution

#print axioms disjoint_haar_of_parent
#print axioms average_coefficient_bound
#print axioms shift_row
#print axioms shift_hit
#print axioms contact_kernel_hit
#print axioms contact_left_hit
end Cliff40.OrbitSourceReadGraph
