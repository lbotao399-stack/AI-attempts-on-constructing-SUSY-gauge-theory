import RadialFrame

/-!
# Radial frame error for arbitrary paths including windings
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

def frameCost (D : ℝ) := 32+4*D

theorem frameCost_pos (p : 0 ≤ D) : 0 < frameCost D := by unfold frameCost; positivity

theorem radial_edge (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops A (D*(n:ℝ)⁻¹^2))
    (x y : FlatSite n) (s : Step) :
    ‖radialFrame A x (torusShift n y (stepVector s)) -
      radialFrame A x y * nativeStep A (x+y) s‖ ≤
      frameCost D*(n:ℝ)⁻¹^2*(1+siteRadius y) := by
  have b := siteRadius_nonneg y
  have e (c : ℂ) (U V : FiberMap) : (c • U)*V = c • (U*V) := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  rw [radialFrame,radialFrame,e]
  refine (weighted_pair _ _ _ _ _ (spoke_norm _ _ _) (taper_bound _).1 (taper_bound _).2
    (by positivity : 0 ≤ 4*siteRadius y*(D*(n:ℝ)⁻¹^2)) (spoke_price hn (by positivity) h x y s)).trans ?_
  refine (add_le_add (taper_step hn y s) le_rfl).trans ?_
  unfold frameCost
  linarith only [mul_nonneg p (sq_nonneg (n:ℝ)⁻¹)]

omit [NeZero n] in
theorem shift_add_left (x y : FlatSite n) (z : Index) :
    torusShift n (x+y) z = x+torusShift n y z := add_assoc _ _ (shiftResidue n z)

theorem frame_triangle (P Q R S : FiberMap) (t : ‖S‖ ≤ 1) :
    ‖P-Q*S‖ ≤ ‖P-R*S‖ + ‖R-Q‖ := by
  have a : P-Q*S = P-R*S + (R-Q)*S := by rw [sub_mul,sub_add_sub_cancel]
  rw [a]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) t)))

theorem frame_path (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops A (D*(n:ℝ)⁻¹^2))
    (x y : FlatSite n) (l : List Step) :
    ‖radialFrame A x (torusShift n y (displacement stepVector l)) -
      radialFrame A x y * spoke A (x+y) l‖ ≤
      frameCost D*(n:ℝ)⁻¹^2*l.length*(1+siteRadius y+l.length) := by
  have q := frameCost_pos p
  induction l generalizing y with
  | nil =>
    rw [show displacement stepVector [] = 0 by simp [displacement],torusShift_zero,
      show spoke A (x+y) [] = 1 from rfl,mul_one,sub_self,norm_zero]
    simp
  | cons s l ih =>
    have a : spoke A (x+y) (s::l) =
        nativeStep A (x+y) s * spoke A (x+torusShift n y (stepVector s)) l := by
      rw [←shift_add_left]; rfl
    have e : displacement stepVector (s::l) =
        stepVector s + displacement stepVector l := by simp [displacement]
    rw [e,←torusShift_add,a,←mul_assoc,List.length_cons,Nat.cast_succ]
    refine (frame_triangle _ _ (radialFrame A x (torusShift n y (stepVector s))) _
      (spoke_norm _ _ _)).trans ?_
    refine (add_le_add (ih _) (radial_edge hn p h x y s)).trans ?_
    have t := radius_step hn y s
    have u : 0 ≤ frameCost D*(n:ℝ)⁻¹^2 := by positivity
    linarith only [u,mul_nonneg u (Nat.cast_nonneg (α:=ℝ) l.length),
      mul_le_mul_of_nonneg_left t (show 0 ≤ frameCost D*(n:ℝ)⁻¹^2*l.length by positivity)]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.frameCost_pos
#print axioms XuGap.MagneticGrid.radial_edge
#print axioms XuGap.MagneticGrid.shift_add_left
#print axioms XuGap.MagneticGrid.frame_triangle
#print axioms XuGap.MagneticGrid.frame_path
