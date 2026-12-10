import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Basic

/-! R111: algebra of native finite-frequency stress filters. This is not the
Wilson transfer construction or the unproved divergence estimate. -/
namespace NativeStress111

theorem clockSymbol (q z : ℝ) (hq : 0 < q) :
    (1-q)^2+q*z = q*((1-q)^2/q+z) := by field_simp

theorem discrepancy (s X Z : ℝ) (hx : s+X ≠ 0) (hz : s+Z ≠ 0) :
    1/(s+X)-1/(s+Z) = (Z-X)/((s+X)*(s+Z)) := by
  field_simp; ring

/-- Adding a hard node multiplies the interpolation remainder by a positive
factor which is decreasing on the tested soft interval. -/
theorem nodeStep (A B x y Z s : ℝ) (hab : B ≤ A) (hb : 0 ≤ B)
    (hxy : x ≤ y) (hy : y ≤ Z) (hs : 0 < s+Z) :
    B*((Z-y)/(s+Z)) ≤ A*((Z-x)/(s+Z)) := by
  have h1 : 0 ≤ (Z-y)/(s+Z) := div_nonneg (by linarith) hs.le
  have h2 : (Z-y)/(s+Z) ≤ (Z-x)/(s+Z) :=
    div_le_div_of_nonneg_right (by linarith) hs.le
  calc
    _ ≤ B*((Z-x)/(s+Z)) := mul_le_mul_of_nonneg_left h2 hb
    _ ≤ _ := mul_le_mul_of_nonneg_right hab (h1.trans h2)

/-- Spectral multiplier of a native centered second derivative, sin²(u)
= z(1-z/4), z=2-2cos(u); polynomial debris are local in time. -/
theorem centeredClock (s z : ℝ) (hd : s+z ≠ 0) :
    z*(1-z/4)/(s+z) = (-s)*(1+s/4)/(s+z) + (1+s/4-z/4) := by
  field_simp; ring

theorem affineLock (k a b v V r R f g h : ℝ) :
    k*f-(1+k)*g+h =
       -k*(v-a)+(V-k*b)+(r-v)-(R-k*V)
       +k*(f-(a-b))-(1+k)*(g-(v-V))+(h-(r-R)) := by ring

theorem controlled (k f g h E : ℝ) (hk : 0 < k) (hg : g ≤ 0) (hh : 0 ≤ h)
    (hE : k*f-(1+k)*g+h ≤ E) : f ≤ E/k := by
  rw [le_div_iff₀ hk]; nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1+k) hg]

end NativeStress111

#print axioms NativeStress111.clockSymbol
#print axioms NativeStress111.discrepancy
#print axioms NativeStress111.nodeStep
#print axioms NativeStress111.centeredClock
#print axioms NativeStress111.affineLock
#print axioms NativeStress111.controlled
