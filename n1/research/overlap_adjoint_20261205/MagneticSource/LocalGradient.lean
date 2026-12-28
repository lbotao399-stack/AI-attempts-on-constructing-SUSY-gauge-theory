import WordSplit
import FreeGradient

/-!
# First differences of the localized field at every center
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
open XuGap.ActualNativeBandKernel (KOp KOp_weighted_summable KOp_weighted_uniform)
open XuGap.ActualNativeSobolev (freqEnergy freqEnergy_nonneg)
open XuGap.ActualNativeInverseSum (freq_comparison liftFreq_radius_pos invRadius invRadius_nonneg)
variable {M R : ℝ}

open XuGap.NativeFourierGradient947 (coordinateStep)

theorem radius_upper (y : FlatSite n) : 1 + siteRadius y ≤ 2*n := by
  have a : ActualNativeInverseSum.radius (liftFreq y) ≤ n := by
    rw [ActualNativeInverseSum.radius,Finset.sup_le_iff]
    exact fun i _ => (ZMod.natAbs_valMinAbs_le (y i)).trans (Nat.div_le_self _ _)
  have b : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have c : siteRadius y ≤ n := by unfold siteRadius; exact_mod_cast a
  linarith only [b,c]

theorem radial_loss (p : 0 ≤ D) (y : FlatSite n) :
    frameCost D*(n:ℝ)⁻¹^2*(1+siteRadius y) ≤ 2*frameCost D*(n:ℝ)⁻¹ := by
  have a := frameCost_pos p
  refine (mul_le_mul_of_nonneg_left (radius_upper y) (by positivity)).trans_eq ?_
  have z : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  field_simp
  ring

theorem localized_cost (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops A (D*(n:ℝ)⁻¹^2))
    (m : ℕ) (x : FlatSite n) (j : Fin 3) (v : Fields n) :
    ‖localTotal m A x j v‖ ≤ 2*frameCost D*(n:ℝ)⁻¹*‖v‖*secondMoment := by
  have u := frameCost_pos p
  refine sum_weight m (local_series _ _ _ _ _) (by positivity) ?_
  intro z
  have a := weight_positive m z
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_right_comm (2*frameCost D*(n:ℝ)⁻¹),mul_pow,← shifted_norm v x z,
    Finset.mul_sum]
  apply sum_le_sum
  intro y _
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (error_offset hn p h m x y j v z).trans ?_
  rw [show frameCost D * absoluteWeight m z * (n:ℝ)⁻¹^2 * (1+siteRadius y) =
    frameCost D*(n:ℝ)⁻¹^2*(1+siteRadius y)*absoluteWeight m z by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (radial_loss p y) a)
    (norm_nonneg _)

theorem localized_step (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops A (D*(n:ℝ)⁻¹^2))
    (m : ℕ) (x : FlatSite n) (j : Fin 3) (v : Fields n) (i : Fin 4) :
    ‖delta (flatSteps n i) (localColor A x j v)‖ ≤
    freeCost * (‖word m A (asSite v)‖ + 2*frameCost D*(n:ℝ)⁻¹*‖v‖*secondMoment) := by
  refine (free_gradient m _ _).trans (mul_le_mul_of_nonneg_left ?_ freeCost_nonneg)
  have t := localized_cost hn p h m x j v
  unfold localTotal at t
  have e := (norm_add_le (localColor A x j (word m A (asSite v)))
    (fullWord (flatSteps n) m (localColor A x j v) -
       localColor A x j (word m A (asSite v)))).trans
    (add_le_add (local_norm A x j (word m A (asSite v))) t)
  rw [add_sub_cancel] at e
  exact e

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.radius_upper
#print axioms XuGap.MagneticGrid.radial_loss
#print axioms XuGap.MagneticGrid.localized_cost
#print axioms XuGap.MagneticGrid.localized_step
