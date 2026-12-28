import RadialPath

/-!
# Commutation with spin, uniform path control and the color restriction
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

theorem spoke_spin (A : Config n) (x : FlatSite n) (l : List Step) (K : SpinOp) :
    Commute (spinLift K) (spoke A x l) := by
  induction l generalizing x with
  | nil => exact Commute.one_right _
  | cons s l ih =>
    change Commute (spinLift K) (nativeStep A x s *
      spoke A (torusShift n x (stepVector s)) l)
    exact (spin_color_commute K _).mul_right (ih _)

theorem frame_spin (A : Config n) (x y : FlatSite n) (K : SpinOp) (u : Fiber) :
    radialFrame A x y (spinLift K u) = spinLift K (radialFrame A x y u) := by
  have e : spoke A x (shortest (liftFreq y)) (spinLift K u) =
      spinLift K (spoke A x (shortest (liftFreq y)) u) :=
    congrArg (fun T : FiberMap => T u) (spoke_spin A x _ K).eq.symm
  rw [radialFrame,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul,e]

theorem frame_offset (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops A (D*(n:ℝ)⁻¹^2))
    (x y : FlatSite n) (z : Index) :
    ‖radialFrame A x (torusShift n y z) - radialFrame A x y * spoke A (x+y) (readPath z)‖ ≤
      frameCost D*(n:ℝ)⁻¹^2*(1+siteRadius y)*(1+indexLength z)^2 := by
  have a := frame_path hn p h x y (readPath z)
  rw [read_end,read_length] at a
  refine a.trans ?_
  rw [mul_assoc (frameCost D * _),mul_assoc (frameCost D * _)]
  have u := frameCost_pos p
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have b := siteRadius_nonneg y
  have c := index_nonneg z
  linarith only [b,c,mul_nonneg b c,mul_nonneg b (sq_nonneg (indexLength z))]

def localColor (A : Config n) (x : FlatSite n) (j : Fin 3) :
    Fields n →ₗ[ℂ] FlatGrid n where
  toFun v := asSite.symm (fun y => radialFrame A x y (readField n v (x+y)) j)
  map_add' u v := by
    apply PiLp.ext
    intro y
    simp only [map_add,asSite,PiLp.add_apply]
    rfl
  map_smul' c v := by
    apply PiLp.ext
    intro y
    simp only [map_smul,asSite,PiLp.smul_apply,RingHom.id_apply]
    rfl

theorem local_value (A : Config n) (x y : FlatSite n) (j : Fin 3) (v : Fields n) :
    localColor A x j v y = radialFrame A x y (readField n v (x+y)) j := rfl

theorem local_center (A : Config n) (x : FlatSite n) (j : Fin 3) (v : Fields n) :
    localColor A x j v 0 = readField n v x j := by
  rw [local_value,frame_center,ContinuousLinearMap.one_apply,add_zero]

theorem local_norm (A : Config n) (x : FlatSite n) (j : Fin 3) (v : Fields n) :
    ‖localColor A x j v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [←(readField n).norm_map v,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
    ←Equiv.sum_comp (Equiv.addLeft x) (fun y => ‖readField n v y‖^2)]
  apply sum_le_sum
  intro y _
  rw [local_value]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (PiLp.norm_apply_le _ _).trans (((radialFrame A x y).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (frame_norm _ _ _)))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.spoke_spin
#print axioms XuGap.MagneticGrid.frame_spin
#print axioms XuGap.MagneticGrid.frame_offset
#print axioms XuGap.MagneticGrid.local_value
#print axioms XuGap.MagneticGrid.local_center
#print axioms XuGap.MagneticGrid.local_norm
