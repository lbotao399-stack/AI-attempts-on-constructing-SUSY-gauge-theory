import MissingPath

/-!
# Resolving each short slot before the occupied projection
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
open Matrix
variable {s : Selection} {K : ℕ}

def walk (A : Config n) (l : List Step) : Fields n →ₗ[ℂ] Fields n where
  toFun := pathField A l
  map_add' x y := by
    have a := path_sub A l (x+y) y
    rw [add_sub_cancel_right] at a
    exact (sub_eq_iff_eq_add.mp a.symm)
  map_smul' c v := by
    induction l with
    | nil => rfl
    | cons s l ih =>
      apply PiLp.ext
      intro x
      change fiberAct (carry A x s) (pathField A l (c • v) (neighbor x s)) =
        c • fiberAct (carry A x s) (pathField A l v (neighbor x s))
      rw [ih,PiLp.smul_apply,map_smul,RingHom.id_apply]

structure RoutedSlot where
  create : Bool
  color : Fin 3
  spin : Fin 4
  path : List Step

def RoutedSlot.atSite (i : RoutedSlot) (A : Config n) (x : Site n) : Source n :=
  (i.create, LinearMap.adjoint (walk A i.path) (fieldUnit (x,i.color) i.spin))

def RoutedSlot.test (i : RoutedSlot) (z : Fiber) : ℂ :=
  if i.create then star (z i.color i.spin) else 0

theorem RoutedSlot.read (i : RoutedSlot) (A : Config n) (x : Site n) (u : Fields n) :
    ⟪u,topSlot (i.atSite A x)⟫_ℂ = i.test (pathField A i.path u x) := by
  simp only [RoutedSlot.test,topSlot,RoutedSlot.atSite]
  split
  · rw [LinearMap.adjoint_inner_right,unit_entry]
    rfl
  · rw [inner_zero_right]

omit [NeZero n] in
theorem RoutedSlot.upper (i : RoutedSlot) (z : Fiber) : ‖i.test z‖ ≤ ‖z‖ := by
  unfold RoutedSlot.test
  split
  · rw [norm_star]
    exact (PiLp.norm_apply_le _ _).trans (PiLp.norm_apply_le _ _)
  · rw [norm_zero]
    exact norm_nonneg _

omit [NeZero n] in
theorem RoutedSlot.change (i : RoutedSlot) (z w : Fiber) :
    ‖i.test z - i.test w‖ ≤ ‖z-w‖ := by
  have a : i.test z - i.test w = i.test (z-w) := by
    simp only [RoutedSlot.test,PiLp.sub_apply,star_sub]
    split <;> simp
  rw [a]
  exact i.upper _

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.RoutedSlot.read
#print axioms XuGap.MagneticGrid.RoutedSlot.upper
#print axioms XuGap.MagneticGrid.RoutedSlot.change
