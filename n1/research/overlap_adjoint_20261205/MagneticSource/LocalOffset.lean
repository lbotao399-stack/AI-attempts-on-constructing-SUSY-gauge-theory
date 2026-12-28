import RadialSpin

/-!
# Pointwise error of one lifted Fourier coefficient at the actual gauge links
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

def localError (m : ℕ) (A : Config n) (x : FlatSite n) (j : Fin 3) (v : Fields n) (z : Index) :=
  spinPath (flatSteps n) m (localColor A x j v) z - localColor A x j (offset m A v z)

def localTotal (m : ℕ) (A : Config n) (x : FlatSite n) (j : Fin 3) (v : Fields n) :=
  fullWord (flatSteps n) m (localColor A x j v) - localColor A x j (word m A (asSite v))

theorem local_series (m : ℕ) (A : Config n) (x : FlatSite n) (j : Fin 3) (v : Fields n) :
    HasSum (localError m A x j v) (localTotal m A x j v) := by
  unfold localTotal
  rw [word_sum]
  exact (word_series _ _ _).sub ((localColor A x j).toContinuousLinearMap.hasSum
    (lift_summable m A v).hasSum)

theorem local_path_value (m : ℕ) (A : Config n) (x y : FlatSite n) (j : Fin 3) (v : Fields n)
    (z : Index) :
    localError m A x j v z y =
      (spinLift (KOp m z) (radialFrame A x (torusShift n y z)
        (readField n v (torusShift n (x+y) z))) -
      spinLift (KOp m z) ((radialFrame A x y * spoke A (x+y) (readPath z))
        (readField n v (torusShift n (x+y) z)))) j := by
  rw [localError,PiLp.sub_apply,spinPath,spinOp_apply,flat_ride,read_end,
    local_value,local_value,read_offset,frame_spin,PiLp.sub_apply,spinLift_apply,
    ContinuousLinearMap.mul_apply,shift_add_left,spinLift_apply,spinLift_apply]
  rfl

theorem error_offset (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops A (D*(n:ℝ)⁻¹^2))
    (m : ℕ) (x y : FlatSite n) (j : Fin 3) (v : Fields n) (z : Index) :
    ‖localError m A x j v z y‖ ≤
      frameCost D * absoluteWeight m z * (n:ℝ)⁻¹^2 * (1+siteRadius y) *
        ‖readField n v (torusShift n (x+y) z)‖ := by
  rw [local_path_value]
  refine (PiLp.norm_apply_le _ _).trans ((lift_chord _ _ (KOp m z) _
    (frame_offset hn p h x y z)).trans ?_)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have q := frameCost_pos p
  have r := siteRadius_nonneg y
  linarith only [mul_le_mul_of_nonneg_left (weight_dominates m z)
    (show 0 ≤ frameCost D*(n:ℝ)⁻¹^2*(1+siteRadius y) by positivity)]

theorem shifted_norm (v : Fields n) (x : FlatSite n) (z : Index) :
    (∑ y, ‖readField n v (torusShift n (x+y) z)‖^2) = ‖v‖^2 := by
  rw [←(readField n).norm_map v,PiLp.norm_sq_eq_of_L2]
  exact Equiv.sum_comp ((Equiv.addLeft x).trans (Equiv.addRight (shiftResidue n z)))
    (fun y => ‖readField n v y‖^2)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.local_series
#print axioms XuGap.MagneticGrid.local_path_value
#print axioms XuGap.MagneticGrid.error_offset
#print axioms XuGap.MagneticGrid.shifted_norm
