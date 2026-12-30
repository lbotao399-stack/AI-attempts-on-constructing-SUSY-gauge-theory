import XuGap.Sprint103PhysicalTail
import Mathlib.Analysis.Normed.Module.Basic

/-! Euler derivatives in the even algebra of ordered square-zero sources.
A scalar exponential is a product of (1 + w) over its individual monomials.
No division on the microscopic field space occurs in this calculation. -/
noncomputable section
namespace XuGap.Sprint103
open Finset
variable {A I : Type*} [CommRing A]

/-- The unit multiplying a normalized numerator when one changes a scalar
prescription. Different monomials may overlap in their source labels. -/
def factor (w : I → A) (S : Finset I) : A := ∏ i ∈ S, (1 + w i)
def undo (w : I → A) (S : Finset I) : A := ∏ i ∈ S, (1 - w i)

theorem factor_unit (w : I → A) (S : Finset I) (hw : ∀ i ∈ S, w i * w i = 0) :
    factor w S * undo w S = 1 := by
  unfold factor undo
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i hi
  calc
    _ = 1 - w i * w i := by ring
    _ = 1 := by rw [hw i hi, sub_zero]

/-- E is the degree derivation. The last premise follows monomial by
monomial from E(w)=degree(w)•w and w²=0. -/
theorem factor_derivative (E : A →+ A)
    (rule : ∀ x y, E (x*y) = E x * y + x * E y)
    (w : I → A) (S : Finset I) (hw : ∀ i ∈ S, w i * w i = 0)
    (he : ∀ i ∈ S, E (w i) * w i = 0) :
    E (factor w S) * undo w S = ∑ i ∈ S, E (w i) := by
  classical
  have h1 : E 1 = 0 := by
    have h := rule 1 1
    simp only [one_mul, mul_one] at h
    exact (add_left_cancel (show E 1 + E 1 = E 1 + 0 by rw [add_zero]; exact h.symm))
  induction S using Finset.induction_on with
  | empty => simp [factor, undo, h1]
  | @insert i S hi ih =>
    have hsub : S ⊆ insert i S := subset_insert _ _
    have hh := fun j hj => hw j (hsub hj)
    have hu := factor_unit w S hh
    have hd := ih hh (fun j hj => he j (hsub hj))
    have hv : (1 + w i) * (1 - w i) = 1 := by
      simpa [factor, undo] using factor_unit w {i} (by simpa using hw i (mem_insert_self i S))
    have hx : E (w i) * (1 - w i) = E (w i) := by
      rw [mul_sub, mul_one, he i (mem_insert_self i S), sub_zero]
    rw [show factor w (insert i S) = (1 + w i) * factor w S from prod_insert hi,
        show undo w (insert i S) = (1 - w i) * undo w S from prod_insert hi,
        rule, map_add, h1, zero_add, sum_insert hi]
    calc
      _ = (E (w i) * (1 - w i)) * (factor w S * undo w S) +
          ((1 + w i) * (1 - w i)) * (E (factor w S) * undo w S) := by ring
      _ = _ := by rw [hx, hu, hv, hd, mul_one, one_mul]

/-- The full numerator M and its one integrated empty coefficient Z are
fixed. Q and z denote their inverses. The Euler logarithmic derivative
of the modified quotient minus that of the original quotient is exact. -/
theorem same_vacuum (E : A →+ A)
    (rule : ∀ x y, E (x*y) = E x * y + x * E y)
    (w : I → A) (S : Finset I) (hw : ∀ i ∈ S, w i * w i = 0)
    (he : ∀ i ∈ S, E (w i) * w i = 0)
    {M Q Z z : A} (hm : M * Q = 1) (hz : Z * z = 1) :
    factor w S * (M*z) * (undo w S * (Q*Z)) = 1 ∧
    E (factor w S * (M*z)) * (undo w S * (Q*Z)) - E (M*z) * (Q*Z) =
      ∑ i ∈ S, E (w i) := by
  have hu := factor_unit w S hw
  have hd := factor_derivative E rule w S hw he
  constructor
  · calc
      _ = (factor w S * undo w S) * (M*Q) * (Z*z) := by ring
      _ = _ := by rw [hu, hm, hz, one_mul, one_mul]
  · rw [rule]
    calc
      _ = E (factor w S) * undo w S * (M*Q) * (Z*z) +
          (factor w S * undo w S - 1) * (E (M*z) * (Q*Z)) := by ring
      _ = _ := by rw [hd, hu, hm, hz, sub_self, zero_mul, add_zero, mul_one, mul_one]

/-- Finite geometric inverse for the marked numerator normalized by Z.
It uses nilpotence in the external labels, with no lower bound on marks. -/
theorem quotient_inverse {x : A} {d : ℕ} (hx : (-x)^d = 0) :
    (1+x) * (∑ j ∈ range d, (-x)^j) = 1 := by
  have hh := mul_geom_sum (-x) d
  rw [hx] at hh
  calc
    _ = - ((-x - 1) * ∑ j ∈ range d, (-x)^j) := by ring
    _ = _ := by rw [hh, zero_sub, neg_neg]

end XuGap.Sprint103
end

#print axioms XuGap.Sprint103.factor_unit
#print axioms XuGap.Sprint103.factor_derivative
#print axioms XuGap.Sprint103.same_vacuum
#print axioms XuGap.Sprint103.quotient_inverse
