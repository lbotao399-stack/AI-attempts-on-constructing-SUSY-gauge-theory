import RadialSlide
import RadialCut

/-!
# The transported local cutoff on the native spin and color fiber
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 450000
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

abbrev FiberMap := Fiber →L[ℂ] Fiber

def radialFrame (A : Config n) (x y : FlatSite n) : FiberMap :=
  (taper y:ℂ) • spoke A x (shortest (liftFreq y))

theorem frame_center (A : Config n) (x : FlatSite n) : radialFrame A x 0 = 1 := by
  have z : liftFreq (0:FlatSite n) = 0 := by funext i; exact ZMod.valMinAbs_zero _
  have s : shortest 0 = [] := by
    apply List.length_eq_zero_iff.mp
    have v : ((shortest 0).length:ℝ) = 0 := (shortest_length 0).trans (by simp [indexLength])
    exact_mod_cast v
  rw [radialFrame,taper_zero,Complex.ofReal_one,one_smul,z,s]
  rfl

theorem frame_norm (A : Config n) (x y : FlatSite n) : ‖radialFrame A x y‖ ≤ 1 := by
  refine (norm_smul_le (taper y:ℂ) (spoke A x (shortest (liftFreq y)))).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (taper_bound _).1]
  exact (mul_le_mul (taper_bound _).2 (spoke_norm _ _ _) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _)

theorem spoke_link (A : Config n) (x y : FlatSite n) (s : Step) :
    spoke A x (shortest (liftFreq y)) * nativeStep A (x+y) s =
      spoke A x (shortest (liftFreq y)++[s]) := by
  have e : torusShift n x (liftFreq y) = x+y := by
    funext i
    simp [torusShift,liftFreq]
  rw [spoke_append,shortest_end,e]
  unfold spoke
  rw [gridPath,gridPath,mul_one]

theorem spoke_price (hn : 8 ≤ n) (p : 0 ≤ δ) (h : loops A δ)
    (x y : FlatSite n) (s : Step) (a : taper y ≠ 0) :
    ‖spoke A x (shortest (liftFreq (torusShift n y (stepVector s)))) -
      spoke A x (shortest (liftFreq y))*nativeStep A (x+y) s‖ ≤ 4*siteRadius y*δ := by
  rw [lift_interior _ _ hn (taper_support _ a),spoke_link,norm_sub_rev]
  exact (spoke_edit p h _ _ _).trans (mul_le_mul_of_nonneg_right (lift_length _) p)

theorem weighted_pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P Q : E) (u v r : ℝ) (hp : ‖P‖ ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hr : 0 ≤ r) (hk : v ≠ 0 → ‖P-Q‖ ≤ r) :
    ‖(u:ℂ) • P - (v:ℂ) • Q‖ ≤ |u-v|+r := by
  have e : ‖((u:ℂ)-(v:ℂ)) • P‖ ≤ |u-v| := by
    refine (norm_smul_le ((u:ℂ)-(v:ℂ)) P).trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans_eq ?_)
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have b : ‖(v:ℂ) • (P-Q)‖ ≤ r := by
    by_cases z : v = 0
    · simpa only [z,Complex.ofReal_zero,zero_smul,norm_zero] using hr
    refine (norm_smul_le (v:ℂ) (P-Q)).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv').trans (hk z)
  have g := (norm_add_le (((u:ℂ)-(v:ℂ)) • P) ((v:ℂ) • (P-Q))).trans (add_le_add e b)
  rwa [sub_smul,smul_sub,sub_add_sub_cancel] at g

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.frame_center
#print axioms XuGap.MagneticGrid.frame_norm
#print axioms XuGap.MagneticGrid.spoke_link
#print axioms XuGap.MagneticGrid.spoke_price
#print axioms XuGap.MagneticGrid.weighted_pair
