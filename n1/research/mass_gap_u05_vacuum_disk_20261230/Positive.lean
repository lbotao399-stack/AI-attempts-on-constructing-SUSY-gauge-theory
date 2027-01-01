import SeaDisk.Factors
import Mathlib.Data.Complex.Order

/-! Coefficientwise positivity for complex polynomials, with the usual partial order on the real axis. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators
open Polynomial
variable {P Q : ℂ[X]} {z y : ℂ} {d k j : ℕ} {r b : ℝ}
open scoped ComplexOrder

def Bright (P : ℂ[X]) := ∀ j : ℕ, 0 ≤ P.coeff j

theorem Bright.add (h : Bright P) (g : Bright Q) : Bright (P+Q) := by
  intro j
  rw [coeff_add]
  exact add_nonneg (h j) (g j)

theorem Bright.mul (h : Bright P) (g : Bright Q) : Bright (P*Q) := by
  intro j
  rw [coeff_mul]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (h _) (g _)

theorem bright_C (h : 0 ≤ z) : Bright (C z) := by
  intro j
  rw [coeff_C]
  split <;> simp [h]

theorem bright_X : Bright X := by
  intro j
  rw [coeff_X]
  split <;> simp

theorem Bright.pow (h : Bright P) (j : ℕ) : Bright (P^j) := by
  induction j with
  | zero => simpa only [pow_zero,map_one] using (bright_C (show (0:ℂ) ≤ 1 from zero_le_one))
  | succ j ih => rw [pow_succ]; exact ih.mul h

theorem pos_real {x : ℝ} (h : 0 ≤ x) : (0:ℂ) ≤ (x:ℂ) :=
  Complex.nonneg_iff.mpr ⟨h,rfl⟩

theorem axis_norm {x : ℂ} (h : 0 ≤ x) : x = (‖x‖:ℂ) := by
  obtain ⟨p,w⟩ := Complex.nonneg_iff.mp h
  have e : x = (x.re:ℂ) := Complex.ext rfl w.symm
  conv_rhs => rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
  exact e

#print axioms SeaDisk.Bright
#print axioms SeaDisk.Bright.add
#print axioms SeaDisk.Bright.mul
#print axioms SeaDisk.bright_C
#print axioms SeaDisk.bright_X
#print axioms SeaDisk.Bright.pow
#print axioms SeaDisk.pos_real
#print axioms SeaDisk.axis_norm

end SeaDisk
end
