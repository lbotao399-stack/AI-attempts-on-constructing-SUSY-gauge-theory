import RadialLift

/-!
# Quadratic cutoff with a first difference vanishing to the scale of a plaquette at the center
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite stepVector_opposite opposite_opposite axisBlocks)
open XuGap.ActualNativeTorusWeight (torusShift torusShift_add torusShift_zero)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualMagneticPathTransport
open XuGap.ActualNativeFinitePath
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeInverseSum (liftFreq radius)
open XuGap.MagneticSpin947 (Spin)
variable {n : ℕ} [NeZero n] {A : Config n} {δ D : ℝ}

def taper (y : FlatSite n) : ℝ := max 0 (1-16*(n:ℝ)⁻¹^2*siteRadius y^2)

omit [NeZero n] in
theorem taper_bound (y : FlatSite n) : 0 ≤ taper y ∧ taper y ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (by positivity))⟩

omit [NeZero n] in
theorem taper_zero (n : ℕ) : taper (0:FlatSite n) = 1 := by simp [taper,siteRadius_zero]

theorem taper_support (y : FlatSite n) (h : taper y ≠ 0) : 4*siteRadius y < n := by
  have p : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have e : 0 < 1-16*(n:ℝ)⁻¹^2*siteRadius y^2 := by
    by_contra! a
    exact h (max_eq_left a)
  apply lt_of_pow_lt_pow_left₀ 2 p.le
  have b := mul_lt_mul_of_pos_left (sub_pos.mp e) (pow_pos p 2)
  rw [show (n:ℝ)^2 * (16*(n:ℝ)⁻¹^2*siteRadius y^2) = 16*siteRadius y^2 by
    rw [inv_pow,mul_comm 16,←mul_assoc,←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]] at b
  linarith only [b]

theorem cutoff_change {x y a : ℝ} (p : 0 ≤ x) (q : 0 ≤ y)
    (u : x ≤ y+1) (v : y ≤ x+1) (z : 0 ≤ a) :
    |max 0 (1-a*y^2) - max 0 (1-a*x^2)| ≤ 2*a*(1+x) := by
  have r : x^2 ≤ y^2+2*(1+x) := by
    nlinarith only [mul_le_mul_of_nonneg_right u (add_nonneg p q),v]
  have s : y^2 ≤ x^2+2*(1+x) := by nlinarith only [pow_le_pow_left₀ q v 2]
  have d : 0 ≤ 2*a*(1+x) := by positivity
  have b := mul_le_mul_of_nonneg_left r z
  have c := mul_le_mul_of_nonneg_left s z
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact max_le (add_nonneg (le_max_left _ _) d) (by
      linarith only [le_max_right 0 (1-a*y^2),c])
  · rw [sub_le_iff_le_add]
    exact max_le (add_nonneg d (le_max_left _ _)) (by
      linarith only [le_max_right 0 (1-a*x^2),b])

theorem taper_step (hn : 8 ≤ n) (y : FlatSite n) (s : Step) :
    |taper (torusShift n y (stepVector s)) - taper y| ≤ 32*(n:ℝ)⁻¹^2*(1+siteRadius y) := by
  have t := radius_step hn (torusShift n y (stepVector s)) (opposite s)
  rw [shift_back] at t
  refine (cutoff_change (siteRadius_nonneg y) (siteRadius_nonneg _) t (radius_step hn y s)
    (by positivity : 0 ≤ 16*(n:ℝ)⁻¹^2)).trans_eq ?_
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.taper_bound
#print axioms XuGap.MagneticGrid.taper_zero
#print axioms XuGap.MagneticGrid.taper_support
#print axioms XuGap.MagneticGrid.cutoff_change
#print axioms XuGap.MagneticGrid.taper_step
