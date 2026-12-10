import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open scoped BigOperators
namespace D06Screw128

/-- Midpoint measurement: diagonal entries may be fractional and need not define a spectral projector of X. -/
theorem midpointNumerator {ι : Type*} (S : Finset ι) (d x : ι → ℚ) (M : ℚ) (n : ℕ)
    (hd : ∀ i ∈ S, 0 ≤ d i) (hx : ∀ i ∈ S, 0 ≤ x i)
    (hm : ∀ i ∈ S, x i ≤ M) :
    (∑ i ∈ S, d i * x i ^ (n+1)) ≤ M^n * (∑ i ∈ S, d i * x i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hp := pow_le_pow_left₀ (hx i hi) (hm i hi) n
  calc
    d i * x i ^ (n + 1) = x i ^ n * (d i * x i) := by rw [pow_succ]; ring
    _ ≤ M ^ n * (d i * x i) := mul_le_mul_of_nonneg_right hp (mul_nonneg (hd i hi) (hx i hi))

/-- Trace-floor normalization (A is the trace of the one-slice mark). -/
theorem midpointFraction (P A M Z : ℚ) (n : ℕ) (hM : 0<M) (hZ : 0<Z)
    (hA : 0≤A) (hP : P ≤ M^n*A) (hden : M^(n+1) ≤ Z) : P / Z ≤ A/M := by
  apply (div_le_div_iff₀ hZ hM).2
  calc
    P*M ≤ (M^n*A)*M := mul_le_mul_of_nonneg_right hP hM.le
    _ = A*M^(n+1) := by rw [pow_succ]; ring
    _ ≤ A*Z := mul_le_mul_of_nonneg_left hden hA

/-- Actual tree Haar-volume powers: only one extra link remains after electric cancellation. -/
theorem treeCount (V J : ℤ) : (4*V*J - (V*J-1)) - 3*V*J = 1 := by ring

/-- Gauge-reduced entropy leaves a surface, not a volume, loss. -/
theorem surfaceLoss (N : ℤ) : (2*N^3+1) - 2*(N-1)*N^2 = 2*N^2 + 1 := by ring

/-- Gap under a fixed sub-thermal exponent when the finite entropy remainder is h. -/
theorem subThermalMargin (δ h V : ℚ)
    (herr : h ≤ (3-6*δ)*V/2) : h+(6*δ-3)*V ≤ -((3-6*δ)*V/2) := by
  nlinarith only [herr]

/-- Recurrence plus monotonicity: avoids comparing a ratio of heat-kernel integrals numerically. -/
theorem besselTwoStep (a b c q : ℚ) (h : a-c=q*b) (hq : 0≤q) (hb : c≤b) :
    (1+q)*c ≤ a := by nlinarith only [h,mul_nonneg hq (sub_nonneg.mpr hb)]

/-- dyadic shell denominator: at y>=1 and sqrt(beta)>=1 the factor in the logarithm is bounded below. -/
theorem dyadicFactor (y s : ℚ) (hy : 1≤y) (hs : 1≤s) :
    (1:ℚ)/4 ≤ s*y/(3*s+y) := by
  have hden : 0<3*s+y := by linarith
  apply (le_div_iff₀ hden).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hy), hs, hy]

/-- Unnormalized measured bad-eigenvector mass; no simultaneous diagonalization with the electric projection. -/
theorem badMass {ι : Type*} (S : Finset ι) (p a : ι → ℚ) (d : ℚ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (ha : ∀ i ∈ S, d ≤ a i) :
    d*(∑ i ∈ S, p i) ≤ ∑ i ∈ S, p i*a i := by
  rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i hi
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (ha i hi) (hp i hi)

/-- Crossing jet: on the high even space each of N steps costs four units plus an even surplus. -/
theorem chargeJet {ι : Type*} (S : Finset ι) (ex : ι → ℕ) :
    ∑ i ∈ S, (4 + 2*ex i) = 4*S.card + 2*(∑ i ∈ S, ex i) := by
  simp [Finset.sum_add_distrib, Finset.sum_mul, mul_comm] 

#print axioms midpointNumerator
#print axioms midpointFraction
#print axioms treeCount
#print axioms surfaceLoss
#print axioms subThermalMargin
#print axioms besselTwoStep
#print axioms dyadicFactor
#print axioms badMass
#print axioms chargeJet
end D06Screw128
