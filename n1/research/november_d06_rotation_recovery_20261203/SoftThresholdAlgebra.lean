import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite algebra of the Wilson mass-source soft matching calculation.
No assertion about continuum covariance, convergence of Brillouin-zone integrals,
or the interacting Gibbs/transfer measure is assumed or formalized here. -/
namespace D06R91

/-- The oriented fundamental iσ₃/2 adjoint charges +1,0,-1, and half-Dirac factor. -/
theorem majoranaCharge : (((1 : ℚ)^2 + 0^2 + (-1)^2) / 2) = 1 := by norm_num

/-- Completion of the common Feynman denominator, one component at a time. -/
theorem shiftedSquares (p k x : ℝ) :
    x*(p+k)^2+(1-x)*p^2=(p+x*k)^2+x*(1-x)*k^2 := by ring

/-- Four-gamma quadratic numerator in the displacement channel, after deleting
the terms odd in the shifted integration variable. -/
theorem shiftedNumerator (lu lv ku kv x : ℝ) :
  (((lu+(1-x)*ku)*(lv-x*kv)+(lv+(1-x)*kv)*(lu-x*ku))+
   ((-lu+(1-x)*ku)*(-lv-x*kv)+(-lv+(1-x)*kv)*(-lu-x*ku)))/2 =
    2*lu*lv-2*x*(1-x)*ku*kv := by ring

/-- Derivative of the contact part of the sphere-averaged bubble,
after clearing the cubic denominator, with t=m²+x(1-x)k². -/
theorem contactDerivative (s t m : ℝ) :
    (-2*m)*(s+t)-4*m*(-s/2-t)=2*m*t := by ring

/-- Mass derivative of the 4D angular averaged exact Clifford numerator,
after clearing (m²+r²)^5. -/
theorem meanTraceDerivative (m r : ℝ) :
  (-(4/3:ℝ)*(12*m^3+12*m*r^2))*(m^2+r^2)
   -8*m*(-(4/3:ℝ)*(3*m^4+6*m^2*r^2+2*r^4))
  =(16/3:ℝ)*m*(3*m^4+6*m^2*r^2+r^4) := by ring

/-- Angular average: E[n₁² n₂²]=1/24 on S³.  This lemma checks
the substitution, not the sphere integration theorem. -/
theorem masslessAngular : 4*(8*(1/24:ℚ)-1)=-(8/3:ℚ) := by norm_num

/-- Radial beta moments B(2,3), B(3,2), B(4,1) in the independent threshold calculation. -/
theorem radialMoments : 3*(1/12:ℚ)+6*(1/12:ℚ)+1/4=1 := by norm_num

/-- The two Ward contractions reduce to the same scalar product. -/
theorem transverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι → ℝ) (j : ι) :
    (∑ i, k i * ((if i=j then (∑ l, k l^2) else 0) - k i*k j)) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [show ∀ i, k i * (k i*k j) = (k i)^2*k j by intro i; ring]
  rw [← Finset.sum_mul]
  ring

/-- Exact finite geometric expansion, retaining the remainder, without an infinite series. -/
theorem finiteExpansion (v : ℝ) (hv : 1+v ≠ 0) (n : ℕ) :
    (1/(1+v)) = (∑ j ∈ Finset.range n, (-v)^j) + (-v)^n/(1+v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, pow_succ]
    field_simp
    ring

/-- Ratio of neighboring Feynman beta factors (j!)²/(2j+1)!;
j and the factorials are expressed through their elementary recurrences. -/
theorem betaStep (j a b : ℝ) (hb : b ≠ 0) (_h1 : 2*j+2 ≠ 0) (_h2 : 2*j+3 ≠ 0) :
    ((j+1)*a)^2/((2*j+3)*(2*j+2)*b) =
      a^2/b * ((j+1)^2/((2*j+2)*(2*j+3))) := by field_simp

/-- Extraction from two even finite-grid samples eliminates a quadratic contaminant. -/
theorem fourthDifference (c b d h : ℝ) :
  (c+b*(2*h)^2+d*(2*h)^4)-4*(c+b*h^2+d*h^4)+3*c = 12*d*h^4 := by ring

/-- Signed bare mass is retained, not replaced by |m|. -/
theorem signedThreshold (T m : ℝ) (hm : m ≠ 0) :
    T*m/2*(1/6)/m^2 = T/(12*m) := by field_simp; ring

/-- Scalar variance decomposition on any test vector, given orthogonal innovations. -/
theorem psdComplement (total innovation means : ℝ)
    (decomp : total = innovation + means) (hi : 0 ≤ innovation) (hm : 0 ≤ means) :
    0 ≤ innovation ∧ innovation ≤ total := by constructor <;> linarith

/-- A finite Gram realization bounds the mixed minor of the joint innovation kernel. -/
theorem crossGram {ι : Type*} (s : Finset ι) (q c : ι → ℝ) :
    (∑ i ∈ s, q i*c i)^2 ≤ (∑ i ∈ s, (q i)^2)*(∑ i ∈ s, (c i)^2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s q c

theorem sharedPivot (dtu dus dts R : ℝ) (ht : dtu ≤ R) (hs : dus ≤ R)
    (h : dts ≤ dtu+dus) : dts ≤ 2*R := by linarith

/-- Under a²-rescaling of the spectral coordinate a quadratic coefficient costs a²,
while constant and linear terms have zero second divided difference. -/
theorem physicalQuadratic (a b c d z : ℝ) (ha : a ≠ 0) :
    (b+c*(a^2*z)+d*(a^2*z)^2)/a^2 = b/a^2+c*z+(a^2*d)*z^2 := by field_simp

/-- From an already-proved 1D Markov bound on the degree-L symbol, the
physical reader costs O(a² L⁴ M). This does not assert a 4D angular bound. -/
theorem axialPrice (a L M q K : ℝ) (h : |q| ≤ K*L^4*M) :
    |a^2*q| ≤ a^2*K*L^4*M := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
  calc _ ≤ a^2 * (K*L^4*M) := mul_le_mul_of_nonneg_left h (sq_nonneg a)
       _ = _ := by ring

#print axioms psdComplement
#print axioms crossGram
#print axioms sharedPivot
#print axioms physicalQuadratic
#print axioms axialPrice
#print axioms majoranaCharge
#print axioms shiftedSquares
#print axioms shiftedNumerator
#print axioms contactDerivative
#print axioms meanTraceDerivative
#print axioms masslessAngular
#print axioms radialMoments
#print axioms transverse
#print axioms finiteExpansion
#print axioms betaStep
#print axioms fourthDifference
#print axioms signedThreshold
end D06R91
