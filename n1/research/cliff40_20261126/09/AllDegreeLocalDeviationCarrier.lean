import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace AllDegreeLocalDeviationCarrier

/-- Even Gaussian shift algebra prior to odd-source sign conversion. -/
theorem even_complete_square {R : Type*} [CommRing R] (y v k c : R)
    (h : c*v=k) : -c*(y+v)^2 + 2*k*(y+v) = -c*y^2+c*v^2 := by
  rw [← h]
  ring

/-- The cut numerator is compared relative to the entire leading reference;
this identity does not replace its true scalar denominator by one. -/
theorem ratio_cross {R : Type*} [CommRing R]
    (p p0 d d0 q : R) (hq : q*p0=p) :
    (p+d)-q*(p0+d0)=d-q*d0 := by
  calc
    (p+d)-q*(p0+d0) = p+d-q*p0-q*d0 := by ring
    _ = d-q*d0 := by rw [hq]; ring

/-- Actual uncut law restores the tail once, not once per source factor. -/
theorem restore_tail {R : Type*} [CommRing R] (p q d tail : R) :
    (1-p)*(q+d)+tail-q=(1-p)*d-p*q+tail := by ring

/-- A uniform proof-disk Cauchy series gives cubic remainder at its physical
point; the actual analytic coefficient receipt is a separate hypothesis. -/
theorem cubic_bound (q : ℝ) (hq : 0≤q) (hhalf : q≤1/2) :
    q^3/(1-q) ≤ 2*q^3 := by
  have hp : 0<1-q := by linarith
  apply (div_le_iff₀ hp).2
  have hnon : 0≤q^3 := by positivity
  nlinarith [mul_nonneg hnon (show 0 ≤ 1-2*q by linarith)]

/-- A nilpotent translation geometric denominator in one coordinate. -/
theorem coordinate_bound (d r : ℝ) (_hd : 0≤d) (hr : 0<r)
    (h : 4*d≤r) : 1/(1-2*d/r) ≤ 2 := by
  have hh : 2*d/r≤1/2 := by
    apply (div_le_iff₀ hr).2
    linarith
  apply (div_le_iff₀ (show 0<1-2*d/r by linarith)).2
  linarith

/-- Dimension-independent reciprocal product control when the total
nilpotent-coordinate translation budget is small. -/
theorem prod_one_sub {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ u i) (h1 : ∀ i ∈ s, u i ≤ 1) :
    1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1-u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h0i : 0 ≤ u i := h0 i (Finset.mem_insert_self i s)
    have h1i : u i ≤ 1 := h1 i (Finset.mem_insert_self i s)
    have h0s : ∀ j ∈ s, 0 ≤ u j := fun j hj => h0 j (Finset.mem_insert_of_mem hj)
    have h1s : ∀ j ∈ s, u j ≤ 1 := fun j hj => h1 j (Finset.mem_insert_of_mem hj)
    have hs := ih h0s h1s
    have hsum : 0 ≤ ∑ j ∈ s, u j := Finset.sum_nonneg h0s
    calc
      1-(u i+∑ j ∈ s,u j) ≤ (1-u i)*(1-∑ j ∈ s,u j) := by
        nlinarith [mul_nonneg h0i hsum]
      _ ≤ (1-u i)*∏ j ∈ s,(1-u j) := mul_le_mul_of_nonneg_left hs (by linarith)

theorem reciprocal_prod_bound {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ u i) (h1 : ∀ i ∈ s, u i ≤ 1)
    (hs : (∑ i ∈ s,u i) ≤ 1/2) :
    1/(∏ i ∈ s,(1-u i)) ≤ 2 := by
  have h := prod_one_sub s u h0 h1
  apply (div_le_iff₀ (show 0 < ∏ i ∈ s,(1-u i) by linarith)).2
  linarith

#print axioms prod_one_sub
#print axioms reciprocal_prod_bound
#print axioms even_complete_square
#print axioms ratio_cross
#print axioms restore_tail
#print axioms cubic_bound
#print axioms coordinate_bound
end AllDegreeLocalDeviationCarrier
