import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace FlatWardFluctuation

/-- The actual quaternion shift loses at most the radial cosine error. -/
theorem curvature_shift_lower (g : ℝ) (hg : 0 ≤ g) (hsmall : g ≤ 1/2) :
    ((3/4:ℝ)*(g/4)-g^2/8)/2 ≥ g/16 := by
  nlinarith [mul_nonneg hg (sub_nonneg.mpr hsmall)]

/-- On the low-curvature clean event both shifted configurations lie in
the high event. Their TWO weighted masses, not the larger curvature alone,
supply this inequality. -/
theorem two_shift_mass {p clean low c : ℝ} (hc : 0 ≤ c)
    (hs : clean-p ≤ low) (hshift : 2*c*low ≤ 2*p) :
    c/(1+c)*clean ≤ p := by
  have hh := mul_le_mul_of_nonneg_left hs hc
  have hq : c*clean ≤ p*(1+c) := by nlinarith
  have hpos : 0 < 1+c := by linarith
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hpos).mpr hq

/-- One full same-V entropy bound pays the moving clean cutoff when the
remaining entropy is at most half the explicit energy barrier. -/
theorem tail_reserve {barrier entropy : ℝ} (h : entropy ≤ barrier/2) :
    -barrier+entropy ≤ -barrier/2 := by linarith

/-- A pointwise log-density perturbation of size eps becomes a multiplicative
factor exp(±2eps) after exact normalization on the same restricted set. -/
theorem normalized_density_ratio {r z eps : ℝ} (he : 0 ≤ eps)
    (hrl : Real.exp (-eps) ≤ r) (hru : r ≤ Real.exp eps)
    (hzl : Real.exp (-eps) ≤ z) (hzu : z ≤ Real.exp eps) :
    Real.exp (-2*eps) ≤ r/z ∧ r/z ≤ Real.exp (2*eps) := by
  have hz : 0 < z := (Real.exp_pos _).trans_le hzl
  constructor
  · apply (le_div_iff₀ hz).mpr
    calc
      Real.exp (-2*eps)*z ≤ Real.exp (-2*eps)*Real.exp eps :=
        mul_le_mul_of_nonneg_left hzu (Real.exp_pos _).le
      _ = Real.exp (-eps) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ r := hrl
  · apply (div_le_iff₀ hz).mpr
    calc
      r ≤ Real.exp eps := hru
      _ = Real.exp (2*eps)*Real.exp (-eps) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (2*eps)*z :=
        mul_le_mul_of_nonneg_left hzl (Real.exp_pos _).le

/-- A local high-curvature event with fixed positive mass yields an
order-one squared scaled observable lower bound (finite expectation algebra). -/
theorem scaled_second_lower {c clean mass cutoff g energy : ℝ}
    (hc : 0 < c) (hclean : 1/2 ≤ clean) (hcut : 0 ≤ cutoff)
    (hg : 0 < g) (hmass : c/(1+c)*clean ≤ mass)
    (he : (cutoff*g)^2*mass ≤ energy) :
    cutoff^2*c/(2*(1+c)) ≤ energy/g^2 := by
  have hpos : 0 < 1+c := by linarith
  have ht : 0 ≤ c/(1+c) := by positivity
  have hm := (mul_le_mul_of_nonneg_left hclean ht).trans hmass
  have hm2 := (mul_le_mul_of_nonneg_left hm (sq_nonneg (cutoff*g))).trans he
  apply (le_div_iff₀ (sq_pos_of_pos hg)).mpr
  convert hm2 using 1 <;> field_simp <;> ring

#print axioms curvature_shift_lower
#print axioms two_shift_mass
#print axioms tail_reserve
#print axioms normalized_density_ratio
#print axioms scaled_second_lower
end FlatWardFluctuation
