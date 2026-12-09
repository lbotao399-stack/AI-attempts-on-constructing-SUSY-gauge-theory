import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite bookkeeping for the local electric spectral theorem. Neither the
original Wilson limit nor a replacement of the scalar mass observable follows
from these algebraic facts. -/
namespace D06ElectricSpectral
open scoped BigOperators

/-- Exactly swap the high/low eigenvalue labels in the backwards term.
The thermal exponent t+v=N, not a change to the physical gap. -/
theorem backwardClock {K : Type*} [Field K] (x r : K) (hr : r ≠ 0) (t v : ℕ) :
    (r*x)^(t+v) * (r^t)⁻¹ = x^(t+v)*r^v := by
  rw [mul_pow, pow_add r]
  field_simp [hr]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem backwardMidpoint (r : K) (hr : 0 ≤ r) (hu : r ≤ 1)
    (N t : ℕ) (ht : t ≤ N/2) : r^(N-t) ≤ r^(N/2) := by
  apply pow_le_pow_of_le_one hr hu
  omega

/-- A positive spectral sum bounds every restricted weight whose ruler
exceeds c, without dropping equal-energy or reverse-orientation terms. -/
theorem positiveWindow {ι : Type*} (w v : ι → K) (c : K) (s U : Finset ι)
    (hsub : s ⊆ U) (h1 : ∀ i ∈ U, 0 ≤ w i) (h2 : ∀ i ∈ U, 0 ≤ v i)
    (hc : ∀ i ∈ s, c ≤ v i) :
    c*(∑ i ∈ s, w i) ≤ ∑ i ∈ U, v i*w i := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ s, v i*w i := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hc i hi) (h1 i (hsub hi))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ =>
      mul_nonneg (h2 i hi) (h1 i hi)

/-- Recurrence off the source for the periodic temporal Poisson kernel with
unnormalized numerator r^t+r^(N-t) and r=e^{-E}. -/
theorem poissonInterior {R : Type*} [CommRing R] (r : R) (n m : ℕ) :
    (1+r^2)*(r^(n+1)+r^(m+1)) =
      r*((r^n+r^(m+2))+(r^(n+2)+r^m)) := by
  simp only [pow_succ]; ring

theorem poissonJump {R : Type*} [CommRing R] (r : R) (n : ℕ) :
    (1+r^2)*(1+r^(n+2))-2*r*(r+r^(n+1)) = (1-r^2)*(1-r^(n+2)) := by
  simp only [pow_succ]; ring

/-- A fixed clock moment of the positive product law is the square of the
one-mode moment. No inference about a two-particle state. -/
theorem productClock {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (r w : ι → R) (t : ℕ) :
    ∑ i ∈ s, ∑ j ∈ s, w i*w j*(r i*r j)^t =
      (∑ i ∈ s, w i*(r i)^t)^2 := by
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow]; ac_rfl

theorem simplexPolynomial {R : Type*} [CommRing R] (x : R) :
    x^3*(1-x)^4 = x^3-4*x^4+6*x^5-4*x^6+x^7 := by ring

/-- Integral over x³ y³ on x+y≤1 after y integration and elementary
antiderivatives; second equality includes spherical factor without π⁻⁴. -/
theorem simplexFactors :
    (1/4:ℚ)*(1/4-4/5+6/6-4/7+1/8)=1/1120 ∧
    (3/8:ℚ)*(1/6)^2*(1/1120)=1/107520 := by constructor <;> norm_num

#print axioms backwardClock
#print axioms backwardMidpoint
#print axioms positiveWindow
#print axioms poissonInterior
#print axioms poissonJump
#print axioms productClock
#print axioms simplexPolynomial
#print axioms simplexFactors
end D06ElectricSpectral
