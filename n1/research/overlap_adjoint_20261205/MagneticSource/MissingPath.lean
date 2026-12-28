import CovariantPath

/-!
# Testing a displaced projected slot against its original missing column
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Op Slot)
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
variable {B : ℝ} {d : Band A B} {u v w t : Fields n}

theorem path_sub (A : Config n) (l : List Step) (v w : Fields n) :
    pathField A l (v-w) = pathField A l v - pathField A l w := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    apply PiLp.ext
    intro x
    change fiberAct (carry A x s) (pathField A l (v-w) (neighbor x s)) =
      fiberAct (carry A x s) (pathField A l v (neighbor x s)) -
        fiberAct (carry A x s) (pathField A l w (neighbor x s))
    rw [ih,PiLp.sub_apply,map_sub]

theorem word_zero (d : Band A B) (hu : u ∈ missing d.F) :
    ‖word d.width (seam A) (asSite u)‖ ≤ 2*B*(n:ℝ)⁻¹^2*‖u‖ := by
  have q := word_graph d u
  rwa [kills_missing (band_graph d).1 u hu,norm_zero,zero_add] at q

theorem one_inverse (n : ℕ) [NeZero n] : (n:ℝ)⁻¹^2 ≤ (n:ℝ)⁻¹ := by
  have a : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.one_le)
  rw [sq]
  exact mul_le_of_le_one_right (by positivity) a

def shiftPrice (D B : ℝ) := B+edgeCost D*(2*B+1)

theorem shiftPrice_nonneg (p : 0 ≤ D) (a : 0 ≤ B) : 0 ≤ shiftPrice D B := by
  have k := edgeCost_nonnegative p
  unfold shiftPrice
  positivity

theorem projected_path (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops (seam A) (D*(n:ℝ)⁻¹^2))
    (d : Band A B) (l : List Step) (hu : u ∈ missing d.F) :
    ‖pathField (seam A) l (particle d u) - u‖ ≤
    shiftPrice D B * (1+l.length) * (n:ℝ)⁻¹ * ‖u‖ := by
  have a := graph_price_nonneg d
  have k := edgeCost_nonnegative p
  refine (norm_sub_le_norm_sub_add_norm_sub _ (pathField (seam A) l u) _).trans ?_
  rw [←path_sub,path_isometry]
  refine (add_le_add (particle_difference d u hu) (covariant_path hn p h d.width l u)).trans ?_
  have e : ‖word d.width (seam A) (asSite u)‖ ≤ 2*B*(n:ℝ)⁻¹*‖u‖ :=
    (word_zero d hu).trans (by gcongr; exact one_inverse n)
  refine (add_le_add (show B*(n:ℝ)⁻¹^2*‖u‖ ≤ B*(n:ℝ)⁻¹*‖u‖ by
    gcongr; exact one_inverse n) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add e le_rfl) k) (Nat.cast_nonneg _))).trans ?_
  unfold shiftPrice
  linarith only [show 0 ≤ B*l.length*(n:ℝ)⁻¹*‖u‖ by positivity,
    show 0 ≤ edgeCost D*(2*B+1)*(n:ℝ)⁻¹*‖u‖ by positivity]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.path_sub
#print axioms XuGap.MagneticGrid.word_zero
#print axioms XuGap.MagneticGrid.one_inverse
#print axioms XuGap.MagneticGrid.shiftPrice_nonneg
#print axioms XuGap.MagneticGrid.projected_path
