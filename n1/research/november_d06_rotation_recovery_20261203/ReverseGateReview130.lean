import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace D06R130ReverseAudit

open scoped BigOperators

-- Reprice on the same original .43 angular cutoff: the slope gives the
-- quadratic exponent guard over every point in the truncated interval.
theorem angularLayer (r : ℝ) (hr : 0 ≤ r) (hd : r ≤ (43/100:ℝ)) :
    4*(11496527/20000000:ℝ)*r^2-(999/1000)*(99/100)*r
      ≤ -(3/10000:ℝ)*r := by
  have hx := mul_nonneg hr (sub_nonneg.mpr hd)
  nlinarith

-- Four-face overlap (on any four-element actual face, not four clocks).
theorem faceSq (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]

-- Explicit one-edge decomposition; m*β^(-1/3), the bandwidth cross, and
-- ΣD*β^(-2/3) are the lower-order remainders, not per-mark constants.
theorem radiusExpansion (A D β b : ℝ) (hβ : β ≠ 0) :
    141*β*((99/5)*A/β+b)^2+8*D*((99/5)*A/β+b)
      = ((1381941/25)*A^2+(792/5)*A*D)/β
          + 282*(99/5)*A*b+141*β*b^2+8*D*b := by
  field_simp
  ring

-- A detected positive grade saturates at U, which cannot occur cold.
-- If both maxima inactive the two losses <2h<T. If exactly one inactive,
-- only one floor is lost; if both active no floor is lost.
noncomputable def grade (x h U : ℝ) : ℝ :=
  if x < h then 0 else min x U

theorem coldFloor (x y h U T : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 0 ≤ h)
    (hT : 2*h ≤ T) (hU : T ≤ U)
    (hcold : grade x h U + grade y h U < T) :
    x+y ≤ T+h := by
  by_cases hxh : x < h <;> by_cases hyh : y < h
  · linarith
  · have gyU : ¬ U ≤ y := by
      intro H
      simp [grade,hxh,hyh,min_eq_right H] at hcold
      linarith
    have hgy : y ≤ U := le_of_lt (lt_of_not_ge gyU)
    simp [grade,hxh,hyh,min_eq_left hgy] at hcold
    linarith
  · have gxU : ¬ U ≤ x := by
      intro H
      simp [grade,hxh,hyh,min_eq_right H] at hcold
      linarith
    have hgx : x ≤ U := le_of_lt (lt_of_not_ge gxU)
    simp [grade,hxh,hyh,min_eq_left hgx] at hcold
    linarith
  · have gy : 0 ≤ min y U := le_min hy (by linarith)
    have gx : 0 ≤ min x U := le_min hx (by linarith)
    have gxU : ¬ U ≤ x := by
      intro H
      simp [grade,hxh,hyh,min_eq_right H] at hcold
      linarith
    have gyU : ¬ U ≤ y := by
      intro H
      simp [grade,hxh,hyh,min_eq_right H] at hcold
      linarith
    have hgx : x ≤ U := le_of_lt (lt_of_not_ge gxU)
    have hgy : y ≤ U := le_of_lt (lt_of_not_ge gyU)
    simp [grade,hxh,hyh,min_eq_left hgx,min_eq_left hgy] at hcold
    linarith

-- Strict ratio monotonicity of fourth binomial vs squared tag fee.
theorem branchPolyMonotone (m : ℝ) (hm : 0 ≤ m) :
    0 < (m+1)^3-(m-3)*(m+2)^2 := by
  nlinarith [sq_nonneg m]

-- For a fixed count of linked paths, each first-hop prefactor is 6/5,
-- independent of n; the actual geometric base is p, not .7. Finite
-- length-margin rational guard with separately certified exp upper bound.
theorem separatePrices :
    (5:ℚ)*(13668/100000)*(1001/1000)*(729/500) < 1 ∧
    (13668/100000:ℚ)*(1001/1000) < 14/100 ∧
    ((1381941/25:ℚ)+2*(792/5))*(108/1000000+1/1000000000)/16 < 376/1000 ∧
    ((108/1000000:ℚ)+1/1000000000)/8 < 1/2800 := by
  norm_num

-- Each true band b lies between spin j and j+J; self/cross enlargement
-- charges the fixed J times actual bandwidth, not a cofinal multiplicity.
theorem selfBand (b j J : ℝ) (hj : 0 ≤ j) (hjb : j ≤ b)
    (hJ : b - j ≤ J) :
    b^2-j^2 ≤ 2*J*b := by
  have hbb : 0 ≤ b := hj.trans hjb
  nlinarith [mul_le_mul_of_nonneg_right hJ hbb,
    mul_nonneg (sub_nonneg.mpr hjb) (sub_nonneg.mpr hjb)]

theorem crossBand (a b j k J : ℝ)
    (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hja : j ≤ a) (hkb : k ≤ b)
    (hA : a-j ≤ J) (hB : b-k ≤ J) :
    a*b-j*k ≤ J*(a+b) := by
  have hba : 0 ≤ b := hk.trans hkb
  have hJ : 0 ≤ J := (sub_nonneg.mpr hja).trans hA
  calc
    a*b-j*k = (a-j)*b + j*(b-k) := by ring
    _ ≤ J*b+j*J := add_le_add (mul_le_mul_of_nonneg_right hA hba)
      (mul_le_mul_of_nonneg_left hB hj)
    _ ≤ J*(a+b) := by nlinarith [mul_le_mul_of_nonneg_right hja hJ]

#print axioms angularLayer
#print axioms faceSq
#print axioms radiusExpansion
#print axioms coldFloor
#print axioms branchPolyMonotone
#print axioms separatePrices
#print axioms selfBand
#print axioms crossBand

end D06R130ReverseAudit
