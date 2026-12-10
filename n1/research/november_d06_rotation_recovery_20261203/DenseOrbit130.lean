import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace D06DenseOrbit130

/-- The orbital triangle/CS loss is only one factor of cardinality, not a product of dimensions. -/
theorem orbitCauchy {ι : Type*} (S : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ S, x i)^2 ≤ (S.card : ℝ) * ∑ i ∈ S, (x i)^2 := by
  simpa only [one_mul, pow_two, Finset.sum_const, nsmul_eq_mul, mul_one] using
    (Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) x)

/-- Budget for the two successive orthogonal projections, retaining their noncommutation. -/
theorem successiveLoss (p q ep eq : ℝ)

    (he : ep ≤ p^2) (hf : eq ≤ (p+q)^2) :
    1 - ep - eq ≥ 1 - p^2 - (p+q)^2 := by linarith

/-- Number of good fresh variables in the two-direction triangular roster. -/
theorem freshCount (V N2 bad high good : ℤ)
    (hgood : good ≥ 2*V - 2*N2 - bad - high)
    (hbad : bad ≤ V/10) (hhigh : high ≤ V/5) :
    good ≥ 2*V - 2*N2 - V/10 - V/5 := by omega

/-- Distinct labels on an unmodified coordinate force an exact zero block. -/
theorem supportGuard (a b A : ℂ) (hne : a ≠ b) (h : a*A=b*A) : A=0 := by
  have h' : (a-b)*A = 0 := by rw [sub_mul,h,sub_self]
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hne)

/-- The same-orbit diagonal term is unchanged by a scalar unit phase. -/
theorem phaseDiagonal (z a : ℂ) (hz : z * star z = 1) : z*a*star z = a := by
  calc
    z*a*star z = a*(z*star z) := by ring
    _ = a := by rw [hz,mul_one]

/-- Character rephasing changes a translation block by its character alone. -/
theorem phaseShift (z w c a : ℂ) (hz : z * star z = 1) (hw : w=c*z) :
    w*a*star z = c*a := by
  rw [hw]
  calc
    c*z*a*star z = c*a*(z*star z) := by ring
    _ = c*a := by rw [hz,mul_one]

#print axioms orbitCauchy
#print axioms successiveLoss
#print axioms freshCount
#print axioms supportGuard
#print axioms phaseDiagonal
#print axioms phaseShift
end D06DenseOrbit130
