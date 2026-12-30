import Regularity.ForceBound
import Regularity.CoverIntegral

/-!
# Localize the commutator to a small disk and a fixed exterior annulus
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset

open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)


variable {a x : Vec} {z C L K ε : ℝ} {N : ℕ} {u : Vec → Fiber}

variable (p : 0 < z) (m : z ≤ 1) (l : ∀ y ∈ Set.Icc (1:ℝ) 2, |2*y*deriv ramp y| ≤ L)

theorem boundary_zero (a x : Vec) (N : ℕ) (v : Trial) (e : deriv (window z) (radSq a x) = 0) :
    boundaryTerm a z N v x = 0 := by
  simp [boundaryTerm,costSlope,e]

theorem boundary_price (a x : Vec) (z : ℝ) (N : ℕ) (v : Trial)
    (s : |costSlope z (radSq a x)| ≤ L) {b : ℝ} (h : sampleWeight a z N x ≤ b) :
    boundaryTerm a z N v x ≤ 2*L^2*b^2*‖v.val x‖^2 := by
  have t : (costSlope z (radSq a x))^2 ≤ L^2 := sq_le_sq.mpr (s.trans (le_abs_self _))
  have e := pow_le_pow_left₀ (sample_pos a x z N).le h 2
  unfold boundaryTerm
  rw [mul_right_comm 2]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left t zero_le_two) e (sq_nonneg _) (by positivity))
    (sq_nonneg _)

include p m l
theorem boundary_bound (b : a ∈ box) (h : Test u) (x : Vec) (N : ℕ) :
    boundaryTerm a z N (trimmed a h) x ≤
      2*L^2*(amplitude z N)^2 * portion (disk a z) u x + 2*L^2 * portion coverBall u x := by
  have o := mul_nonneg (show 0 ≤ 2*L^2 by positivity) (portion_nonneg coverBall u x)
  have i := mul_nonneg (show 0 ≤ 2*L^2*(amplitude z N)^2 by positivity)
    (portion_nonneg (disk a z) u x)
  rcases lt_or_ge (radSq a x) z with g | g
  · rw [boundary_zero a x N _ (window_d_start p g)]
    exact add_nonneg i o
  rcases le_or_gt (radSq a x) (2*z) with t | t
  · refine le_add_of_le_of_nonneg ?_ o
    have d := boundary_price a x z N (trimmed a h) (slope_small p m l g t)
      (weight_bound p m a x N)
    rw [portion,Set.indicator_of_mem (show x ∈ disk a z from t),density]
    rw [(trimmed_eq h (show radSq a x ≤ 32 by linarith)).eq_of_nhds] at d
    exact d
  rcases lt_or_ge (radSq a x) 16 with r | r
  · rw [boundary_zero a x N _ (window_d_middle p t r)]
    exact add_nonneg i o
  rcases le_or_gt (radSq a x) 32 with w | w
  · refine le_add_of_nonneg_of_le i ?_
    have d := boundary_price a x z N (trimmed a h) (slope_large p m l r w)
      (scale_outside p N r)
    rw [portion,Set.indicator_of_mem (in_cover b w),density]
    rw [(trimmed_eq h w).eq_of_nhds,one_pow,mul_one] at d
    exact d
  rw [boundary_zero a x N _ (window_d_end z w)]
  exact add_nonneg i o

#print axioms XuGap.MagneticGrid.Regularity.boundary_zero
#print axioms XuGap.MagneticGrid.Regularity.boundary_price
#print axioms XuGap.MagneticGrid.Regularity.boundary_bound

end XuGap.MagneticGrid.Regularity
