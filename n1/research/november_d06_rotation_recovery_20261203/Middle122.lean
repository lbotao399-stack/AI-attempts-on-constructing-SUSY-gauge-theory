import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- R122 exact algebra fragments. Analytic Wilson and thermal estimates are not premises
   silently certified by these theorems. Native fixed-rank exterior inversion applies
   in any unital ring, and does not divide by a number-valued fermion Pfaffian. -/
namespace D06.Middle122

def truncInv {A : Type*} [Ring A] (x : A) : ℕ → A
  | 0 => 0
  | n+1 => 1 + truncInv x n * x

theorem truncIdentity {A : Type*} [Ring A] (x : A) (n : ℕ) :
    (1-x)*truncInv x n = 1-x^n := by
  induction n with
  | zero => simp [truncInv]
  | succ n ih =>
    rw [truncInv]
    calc
      (1-x)*(1+truncInv x n*x) = (1-x)+((1-x)*truncInv x n)*x := by noncomm_ring
      _ = 1-x^(n+1) := by rw [ih, pow_succ]; noncomm_ring

theorem bodyOneInverse {A : Type*} [Ring A] (x : A) (n : ℕ) (h : x^n=0) :
    (1-x)*truncInv x n = 1 := by rw [truncIdentity,h,sub_zero]

theorem weightedInnovation {A : Type*} [Ring A] (z b a f : A)
    (rightInv : z*b=1) : (a-z*(b*a))*f=0 := by
  rw [← mul_assoc z b a, rightInv, one_mul, sub_self, zero_mul]

theorem covarianceExpansion {A : Type*} [CommRing A] (ox oy rx ry : A) :
    ox*oy-rx*ry = (ox-rx)*oy+rx*(oy-ry) := by ring

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
theorem stapleExponent (b j q t : R) (hb : 0<b) (ht : t=j/(4*b)) :
    4*b*t^2-2*(j-q)*t= -j^2/(4*b)+2*q*t := by
  rw [ht]; field_simp [ne_of_gt hb]; ring

theorem contourSpend (h b j q t k : R) (hh : 0≤h) (hb : h≤6*b)
    (hcos : k ≤ (2/3:R)*t^2) :
    h*k - 2*(j-q)*t ≤ 4*b*t^2 - 2*(j-q)*t := by
  have h1 := mul_le_mul_of_nonneg_left hcos hh
  have h2 := mul_le_mul_of_nonneg_right hb (show (0:R) ≤ (2/3:R)*t^2 by positivity)
  linarith

theorem maxSpinFromSpend (cap δ β ell a L : R)
    (h : δ*β*(1+ell)<cap) (hc : cap ≤ L+a*L) (hL : 0<L) :
    δ*β*(1+ell)/L-1<a := by
  apply sub_lt_iff_lt_add.mpr
  apply (div_lt_iff₀ hL).mpr
  linarith

theorem effectiveSpare (d : R) (hd : d ≠ 0) :
    12*d+d^2/5 < 12*d+d^2/4 := by nlinarith [sq_pos_of_ne_zero hd]

theorem exampleLower :
    (3/8:ℚ) < 8*(471/20000)*(19901/10000)+(471/20000)^2/4 := by norm_num
theorem exampleUpper :
    8*(471/20000)*(19902/10000) < (3/8:ℚ) := by norm_num

end D06.Middle122
#print axioms D06.Middle122.truncIdentity
#print axioms D06.Middle122.bodyOneInverse
#print axioms D06.Middle122.weightedInnovation
#print axioms D06.Middle122.covarianceExpansion
#print axioms D06.Middle122.stapleExponent
#print axioms D06.Middle122.contourSpend
#print axioms D06.Middle122.maxSpinFromSpend
#print axioms D06.Middle122.effectiveSpare
#print axioms D06.Middle122.exampleLower
#print axioms D06.Middle122.exampleUpper
