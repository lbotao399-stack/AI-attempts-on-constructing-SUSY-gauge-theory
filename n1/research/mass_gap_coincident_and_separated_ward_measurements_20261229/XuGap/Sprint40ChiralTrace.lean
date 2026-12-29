import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Reading an opposite-chirality pair from the normalized fine source

At a finite cutoff, i indexes a site and an adjoint color. The active Weyl
spin has ordered components false, true and C⁻¹(false,true) = s with s² = 1.
The two ordinary probes have this chirality. The measured pair has one
letter of each chirality, in that order. All coefficients below are
integrated numerators, so this calculation needs no conditional inverse.

The only axial input is the vanishing of the *centered* (3,1) coefficient
(AP Common, Q). The pair may include a signed opposite-chirality bilinear
counterterm. The numerical field-order counterterm is w in numerator units.
-/

namespace XuGap.Sprint40

open Finset

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Entry of the original local skew contact between two active letters. -/
def contact (s : K) (i : I) (a : Bool) (j : I) (b : Bool) : K :=
  if i = j then
    match a, b with
    | false, true => s
    | true, false => -s
    | _, _ => 0
  else 0

/-- M j b r retains the coefficient of spin b but uses spin r in the field.
Q i j b has two additional ordered *raw* letters at i before that term.
The opposite leg and both link coefficients are inside the same integral. -/
structure Read (K I : Type*) where
  M : I → Bool → Bool → K
  Q : I → I → Bool → K

variable (D : Read K I) (s z w : K)

/-- Centering in field order p q r y. Only p,q,r have the active chirality. -/
def centered (i j : I) (b : Bool) : K :=
  D.Q i j b + s * D.M j b b -
    contact s i false j b * D.M i b true +
    contact s i true j b * D.M i b false

omit [Fintype I] in
/-- The crossed terms only occur at i=j. In that case the coefficient and
the replacement field have the same site and color. -/
theorem oneLetter (i j : I) (b : Bool) (h : centered D s i j b = 0) :
    D.Q i j b + s * D.M j b b = if i = j then s * D.M j b b else 0 := by
  by_cases e : i = j
  · subst j
    cases b <;> simp [centered, contact] at h ⊢ <;> linear_combination h
  · simpa [centered, contact, e] using h

def piece (i : I) : K := ∑ b : Bool, D.M i b b

def pairNumerator : K := ∑ j : I, piece D j

def fourNumerator (i : I) : K := ∑ j : I, ∑ b : Bool, D.Q i j b

/-- The discarded current-source coefficient is negative in source order.
Here z is the single integrated vacuum. The quartic sign is positive.
The normalized logarithm has the same mixed coefficient as the quotient
since all single-mark / single-probe covariances vanish by color. -/
def mixed (i : I) : K :=
  (fourNumerator D i - s * w) / z - s * (-(pairNumerator D + w) / z)

omit [DecidableEq I] in
/-- Multiplication back by the full mark-dependent divisor. -/
theorem quotientCoefficient (hz : z ≠ 0) (i : I) (u : K) :
    u = mixed D s z w i ↔
      z * u + s * (-(pairNumerator D + w)) = fourNumerator D i - s * w := by
  unfold mixed
  rw [← mul_div_assoc, ← sub_div, eq_div_iff hz, mul_comm u z, eq_sub_iff_add_eq]

omit [DecidableEq I] in
/-- A strictly numerical local counterterm is invisible in this response. -/
theorem numericalShift (i : I) (c : K) :
    mixed D s z (w + c) i = mixed D s z w i := by
  unfold mixed
  ring

theorem localCancellation
    (h : ∀ i j b, centered D s i j b = 0) (i : I) :
    fourNumerator D i + s * pairNumerator D = s * piece D i := by
  unfold fourNumerator pairNumerator piece
  rw [mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ j : I, if i = j then s * (∑ b : Bool, D.M j b b) else 0 := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      simp_rw [oneLetter D s i j _ (h i j _)]
      by_cases e : i = j <;> simp [e, mul_sum]
    _ = _ := by simp

/-- One Hessian entry detects precisely the contribution with this active
site and color, including both components of the Weyl spinor. -/
theorem localRecovery (hs : s * s = 1)
    (h : ∀ i j b, centered D s i j b = 0) (i : I) :
    s * mixed D s z w i = piece D i / z := by
  have e := localCancellation D s h i
  calc
    _ = s * ((fourNumerator D i + s * pairNumerator D) / z) := by
      unfold mixed
      ring
    _ = _ := by rw [e, ← mul_div_assoc, ← mul_assoc, hs, one_mul]

/-- A profile can be applied after taking the response, even if the
unweighted pair has coincident supports. -/
theorem weightedRecovery (hs : s * s = 1)
    (h : ∀ i j b, centered D s i j b = 0) (f : I → K) :
    (∑ i : I, f i * (s * mixed D s z w i)) =
      (∑ i : I, f i * piece D i) / z := by
  rw [Finset.sum_div]
  exact sum_congr rfl fun i _ => by rw [localRecovery D s z w hs h i, mul_div_assoc]

/-- Add back exactly the scalar counterterm once in field order. -/
theorem fullRecovery (hs : s * s = 1)
    (h : ∀ i j b, centered D s i j b = 0) :
    (∑ i : I, s * mixed D s z w i) + w / z = (pairNumerator D + w) / z := by
  simp_rw [localRecovery D s z w hs h]
  rw [← Finset.sum_div, ← add_div]
  rfl

end XuGap.Sprint40

#print axioms XuGap.Sprint40.oneLetter
#print axioms XuGap.Sprint40.quotientCoefficient
#print axioms XuGap.Sprint40.numericalShift
#print axioms XuGap.Sprint40.localCancellation
#print axioms XuGap.Sprint40.localRecovery
#print axioms XuGap.Sprint40.weightedRecovery
#print axioms XuGap.Sprint40.fullRecovery
