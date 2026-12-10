import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite certificates for the coefficient, EGF and endpoint-star parts of the
R121 original-Wilson source argument. Not a formalization of the thermal estimates. -/
namespace D06R121Middle
/-- Even Laurent Fourier coefficient at absolute angular index k of the
integral SU(2) spin-j character, in z=exp(2iθ). -/
def charCoeff (j k : ℕ) : ℤ := if k ≤ j then 1 else 0

theorem char_outer_pair (j k : ℕ) :
    charCoeff (j+1) k - charCoeff j k = if k = j+1 then 1 else 0 := by
  unfold charCoeff
  split_ifs <;> omega

theorem square_trace_fourier (j k : ℕ) :
    charCoeff 0 k + charCoeff (j+1) k - charCoeff j k =
       charCoeff 0 k + (if k = j+1 then 1 else 0) := by
  rw [← char_outer_pair]; ring

/-- SU(2) Weyl integral on a real even Laurent polynomial, c0-c1. -/
theorem square_haar_scalar (d : ℕ) (hd : 2 ≤ d) :
    (charCoeff 0 0 + charCoeff d 0 - charCoeff (d-1) 0) -
    (charCoeff 0 1 + charCoeff d 1 - charCoeff (d-1) 1) = 1 := by
  unfold charCoeff
  split_ifs <;> omega

theorem projector_price (d : ℕ) :
    ∑ j ∈ Finset.range (d+1), (2*j+1) = (d+1)^2 := by
  induction d with
  | zero => decide
  | succ d h =>
    rw [Finset.sum_range_succ, h]
    ring

theorem even_factorial (n : ℕ) :
    (n.factorial)^2 ≤ (2*n).factorial := by
  have d := Nat.factorial_mul_factorial_dvd_factorial (k:=n) (n:=2*n) (by omega)
  rw [show 2*n-n=n by omega] at d
  simpa [pow_two] using Nat.le_of_dvd (Nat.factorial_pos _) d

theorem no_link_prefactor (u v : ℚ) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    u+v-1 ≤ u*v := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

theorem spectral_spend {ι : Type*} (s : Finset ι) (a b : ι → ℕ) (M : ℕ)
    (ha : ∀ i ∈ s, a i ≤ M) :
    (∑ i ∈ s, a i * (1+a i+b i)) ≤ M * (∑ i ∈ s, (1+a i+b i)) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (ha i hi)

theorem both_ends (j su sv qu qv : ℕ) (hu : j ≤ su+qu) (hv : j ≤ sv+qv) :
    2*j ≤ su+sv+qu+qv := by omega

theorem three_frontiers (j su sv sw qu qv qw : ℕ)
    (hu : j ≤ su+qu) (hv : j ≤ sv+qv) (hw : su ≤ sw+qw) :
    4*j ≤ j+su+sv+sw+2*qu+qv+qw := by omega

theorem one_of_five (a b c d e j q t : ℕ)
    (h : j ≤ a+b+c+d+e+q) (ht : 5*t+q < j) :
    t<a ∨ t<b ∨ t<c ∨ t<d ∨ t<e := by omega

#print axioms char_outer_pair
#print axioms square_trace_fourier
#print axioms square_haar_scalar
#print axioms projector_price
#print axioms even_factorial
#print axioms no_link_prefactor
#print axioms spectral_spend
#print axioms both_ends
#print axioms three_frontiers
#print axioms one_of_five
end D06R121Middle
