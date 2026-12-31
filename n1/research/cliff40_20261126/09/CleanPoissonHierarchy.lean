import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CleanPoissonHierarchy

/-- Weighted energy gives the H² budget once the first-gradient
resolvent norm is paid. Squared form avoids any additional regularity. -/
theorem hessian_energy (h2 x d beta k : ℝ)
    (hb : 0<beta) (hk : 0<k) (hd : 0≤d)
    (h : h2+beta*k/4*x^2≤x*d)
    (hx : x≤4*d/(beta*k)) :
    h2≤4*d^2/(beta*k) := by
  have hh : 0≤beta*k/4*x^2 := by positivity
  have hxd := mul_le_mul_of_nonneg_right hx hd
  calc
    h2≤x*d := by linarith
    _≤(4*d/(beta*k))*d := hxd
    _=4*d^2/(beta*k) := by ring

/-- The two separate row/column weighted bounds, combined by a
geometric mean, do not silently give their full product. -/
theorem two_index_geomean (a b c x : ℝ)
    (ha : 0≤a) (_hb : 0≤b) (hc : 0≤c) (hx : 0≤x)
    (h1 : x≤c*a) (h2 : x≤c*b) :
    x^2≤c^2*a*b := by
  have h := mul_le_mul h1 h2 hx (mul_nonneg hc ha)
  nlinarith

/-- Fixed-weight product rule closure, with first and second
original mark derivative costs. -/
theorem gamma_gradient (out h v L M A c1 c2 : ℝ)
    (hL : 0≤L) (hM : 0≤M)
    (hh : h≤c1*A) (hv : v≤c2*A)
    (ho : out≤h*L+v*M) :
    out≤(c1*L+c2*M)*A := by
  have h1:=mul_le_mul_of_nonneg_right hh hL
  have h2:=mul_le_mul_of_nonneg_right hv hM
  nlinarith

/-- One distant extraction remains in the unweighted norm through
each later merge; no assertion of repeated spatial extraction. -/
theorem amplitude_preserved (A B c p q fact : ℝ)
    (hc : 0≤c) (_hp : 0≤p) (_hf : 0≤fact)
    (hA : A≤fact*p) (hB : B≤c*A*q) (hq : 0≤q) :
    B≤fact*(c*p*q) := by
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hc) hq
  nlinarith

/-- Uniform factorial coefficient price yields the usual 1/m factor
after division by the Taylor factorial (abstract positive arithmetic). -/
theorem factorial_price (m fac a b : ℝ)
    (hm : 0<m) (hf : 0<fac) (h : a≤fac*b) :
    a/(m*fac)≤b/m := by
  have hmfac : 0<m*fac := mul_pos hm hf
  apply (div_le_div_iff₀ hmfac hm).2
  have hh := mul_le_mul_of_nonneg_right h hm.le
  nlinarith

/-- Convolution of the three-point star factors leaves a summable
half-exponent in the connecting coordinate. -/
theorem star_convolution (k d a b : ℝ)
    (hk : 0≤k) (h : d≤a+b) :
    Real.exp (-k*a)*Real.exp (-k*b/2)≤
      Real.exp (-k*d/2)*Real.exp (-k*a/2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left h hk]

#print axioms hessian_energy
#print axioms two_index_geomean
#print axioms gamma_gradient
#print axioms amplitude_preserved
#print axioms factorial_price
#print axioms star_convolution

end CleanPoissonHierarchy
