import LocalShell

/-!
# Summing the radial errors over the unchanged countable support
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

theorem weight_positive (m : ℕ) (z : Index) : 0 ≤ absoluteWeight m z :=
  (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans (weight_dominates m z)

theorem sum_weight {E : Type} [NormedAddCommGroup E] (m : ℕ) {f : Index → E} {u : E}
    (a : HasSum f u) {c : ℝ} (p : 0 ≤ c) (e : ∀ z, ‖f z‖ ≤ c*absoluteWeight m z) :
    ‖u‖ ≤ c*secondMoment := by
  have b : Summable (absoluteWeight m) := KOp_weighted_summable m 2
  have s := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) e (b.mul_left c)
  rw [←a.tsum_eq]
  refine (norm_tsum_le_tsum_norm s).trans ((s.tsum_le_tsum e (b.mul_left c)).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (KOp_weighted_uniform m 2) p

theorem center_error (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops A (D*(n:ℝ)⁻¹^2))
    (m : ℕ) (x : FlatSite n) (j : Fin 3) (v : Fields n) :
    ‖localTotal m A x j v 0‖ ≤ frameCost D*(n:ℝ)⁻¹^2*‖v‖*secondMoment := by
  have r := frameCost_pos p
  have a := (PiLp.proj (𝕜:=ℂ) 2 (fun _ : FlatSite n => Spin) 0).hasSum
    (local_series m A x j v)
  change HasSum (fun z => localError m A x j v z 0) (localTotal m A x j v 0) at a
  refine sum_weight m a (by positivity) ?_
  intro z
  have b := error_offset hn p h m x 0 j v z
  rw [siteRadius_zero,add_zero,mul_one] at b
  have c (y) : ‖readField n v y‖ ≤ ‖v‖ :=
    (PiLp.norm_apply_le _ _).trans_eq ((readField n).norm_map v)
  have d := weight_positive m z
  exact b.trans ((mul_le_mul_of_nonneg_left (c _) (by positivity)).trans_eq (by ring))

theorem annulus_error (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops A (D*(n:ℝ)⁻¹^2))
    (m : ℕ) (x : FlatSite n) (j : Fin 3) (v : Fields n) (s : 0 < R)
    (q : 0 ≤ M) (b : ∀ y, ‖readField n v y‖ ≤ M) :
    ‖divideRadial n (localTotal m A x j v)‖ ≤
      frameCost D*(9*R*M + R⁻¹*‖v‖)*secondMoment := by
  have r := frameCost_pos p
  have a := (divideRadial n).toContinuousLinearMap.hasSum (local_series m A x j v)
  change HasSum (fun z => divideRadial n (localError m A x j v z))
    (divideRadial n (localTotal m A x j v)) at a
  refine sum_weight m a (by positivity) ?_
  intro z
  exact (radial_l2 s (fun y => ‖readField n v (torusShift n (x+y) z)‖)
    (fun _ => norm_nonneg _) (fun _ => b _) (shifted_norm v x z)
    (mul_nonneg r.le (weight_positive m z)) q (norm_nonneg _) (localError m A x j v z)
    (fun y => error_offset hn p h m x y j v z)).trans_eq (by ring)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.weight_positive
#print axioms XuGap.MagneticGrid.sum_weight
#print axioms XuGap.MagneticGrid.center_error
#print axioms XuGap.MagneticGrid.annulus_error
