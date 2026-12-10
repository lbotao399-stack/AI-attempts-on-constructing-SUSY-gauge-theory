import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Finite routing, extension, physical normalization and observability bookkeeping.
The original Wilson transfer, analytic Fourier estimates and continuum limit are not formalized here. -/
namespace D06.R118Angular
open scoped BigOperators
def bad (x y z : Fin 4) : Bool :=
  decide ((x=0 ∧ y=0 ∧ z=0) ∨
    (x≠0 ∧ y≠0 ∧ z≠0 ∧
     ((x≠y ∧ y≠z ∧ z≠x) ∨
      (x=y ∧ z.val=x.val%3+1) ∨ (x=z ∧ y.val=x.val%3+1) ∨
      (y=z ∧ x.val=y.val%3+1))))

theorem exceptional_four : ∀ a b c d : Fin 4,
    bad a b c && bad a b d && bad a c d && bad b c d = true →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by decide

theorem removed_fifteen :
    (Finset.univ.filter (fun x : Fin 4 × Fin 4 × Fin 4 =>
      x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 ∧ bad x.1 x.2.1 x.2.2 = true)).card = 15 := by decide

section Matrix
variable {α ι κ : Type*} [Ring α] [Fintype ι] [Fintype κ] [DecidableEq κ]
theorem right_inverse (V : Matrix κ ι α) (M : Matrix ι ι α) (U : Matrix ι κ α)
    (Ginv : Matrix κ κ α) (h : (V*M*U)*Ginv = 1) :
    V * ((M*U)*Ginv) = 1 := by simpa only [Matrix.mul_assoc] using h

theorem selected_coefficients (V : Matrix κ ι α) (E : Matrix ι κ α)
    (J : Matrix κ κ α) (h : V*E=1) : V * ((E*J)*V) = J*V := by
  calc
    _ = (V*E)*(J*V) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.one_mul]

theorem complement_zero [DecidableEq ι] (V : Matrix κ ι α) (E : Matrix ι κ α) (h : V*E=1) :
    V*(1-E*V) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h, Matrix.one_mul, sub_self]

theorem project_product (V : Matrix κ ι α) (E : Matrix ι κ α) (J J' : Matrix κ κ α)
    (h : V*E=1) : ((E*J)*V)*((E*J')*V) = (E*(J*J'))*V := by
  calc
    _ = (E*J)*(((V*E)*J')*V) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.one_mul]; simp only [Matrix.mul_assoc]
end Matrix

theorem masked_thermal_pair {ι : Type*} (S : Finset ι) (a b c : ι → ℝ)
    (h : ∀ u ∈ S, c u = 0) : (∑ u ∈ S, (a u + b u)*c u) = 0 := by
  apply Finset.sum_eq_zero
  intro u hu
  simp [h u hu]

theorem physical_fourier_price (a b k M : ℝ) (ha : a ≠ 0) :
    a⁻¹^2 * (a*b)^4 * b^4 * k^4 * (b*k)^4 * M = M*a^2*b^12*k^8 := by
  field_simp

theorem invert_observation (x y t : ℝ)
    (h : x ≤ y + t*y + x/3) : x ≤ (3/2)*(1+t)*y := by nlinarith

theorem squared_shortcut (x y t c : ℝ) (hx : 0 ≤ x) (h : x ≤ c*(1+t)*y) :
    x^2 ≤ c^2*(1+t)^2*y^2 := by
  calc
    _ ≤ (c*(1+t)*y)^2 := pow_le_pow_left₀ hx h 2
    _ = _ := by ring

theorem clock_shift_clear (m s r t : ℤ) (hs : 0 ≤ s)
    (h1 : m ≤ r) (h2 : r ≤ 2*m) (lo : -(m*s) ≤ 2*t) (hi : 2*t ≤ m*s) :
    m*s ≤ 2*(t+r*s) ∧ 2*(t+r*s) ≤ 5*m*s := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) hs]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h2) hs]

theorem cut_inverse_loss (α γ x : ℝ) (h : 4*α+2 ≤ γ) (hx : 0 ≤ x) :
    4*α*x-γ*x ≤ -(2*x) := by nlinarith [mul_nonneg (sub_nonneg.mpr h) hx]

#print axioms exceptional_four
#print axioms removed_fifteen
#print axioms right_inverse
#print axioms selected_coefficients
#print axioms complement_zero
#print axioms project_product
#print axioms masked_thermal_pair
#print axioms physical_fourier_price
#print axioms invert_observation
#print axioms squared_shortcut
#print axioms clock_shift_clear
#print axioms cut_inverse_loss
end D06.R118Angular
