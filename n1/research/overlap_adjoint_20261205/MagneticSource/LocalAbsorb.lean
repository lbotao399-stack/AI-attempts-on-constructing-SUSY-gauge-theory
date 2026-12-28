import LocalPoint

/-!
# Closing the maximum bound with a radius selected before the graph and letter weights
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

theorem fiber_site (u : Fiber) {b : ℝ} (p : 0 ≤ b) (h : ∀ j, ‖u j‖ ≤ b) : ‖u‖ ≤ 3*b := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  refine (sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  linarith only [sq_nonneg b]

theorem absorb_color {T b u w : ℝ} (hT : 0 < T) (p : 0 < b) (q : 0 ≤ u)
    (s : M ≤ 3*(b*(u + T⁻¹^2*w +
      (T/(6*b))*T⁻¹*M + (T/(6*b))⁻¹*T⁻¹*w))) :
    M ≤ 6*b*(1+6*b)*(u+T⁻¹^2*w) := by
  have e : T/(6*b)*T⁻¹*M = M/(6*b) := by field_simp; ring
  have f : (T/(6*b))⁻¹*T⁻¹*w = 6*b*T⁻¹^2*w := by
    rw [inv_div,div_eq_mul_inv]; ring
  rw [e,f] at s
  have a : b*(M/(6*b)) = M/6 := by field_simp; ring
  linarith only [s,a,show 0 ≤ b^2*u by positivity]

def pointCost (D : ℝ) := 6*colorCost D*(1+6*colorCost D)

theorem pointCost_pos (p : 0 ≤ D) : 0 < pointCost D := by
  have := colorCost_pos p
  unfold pointCost
  positivity

theorem native_point (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops A (D*(n:ℝ)⁻¹^2))
    (m : ℕ) (v : Fields n) (x : FlatSite n) :
    ‖readField n v x‖ ≤ pointCost D*(‖word m A (asSite v)‖ + (n:ℝ)⁻¹^2*‖v‖) := by
  have r := colorCost_pos p
  have t : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  obtain ⟨y,_,a⟩ := exists_max_image (univ : Finset (FlatSite n)) (fun z => ‖readField n v z‖)
    univ_nonempty
  have b (z) := a z (mem_univ _)
  refine (b x).trans (absorb_color t r (norm_nonneg _) ?_)
  have d := color_point hn p h m v (by positivity : 0 < (n:ℝ)/(6*colorCost D))
    (norm_nonneg _) b y
  exact fiber_site _ (by positivity) d

theorem word_point (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops A (D*(n:ℝ)⁻¹^2))
    (m : ℕ) (v : Fields n) (x : ActualFiniteSU2OverlapU01.Site n) :
    ‖v x‖ ≤ pointCost D*(‖word m A (asSite v)‖ + (n:ℝ)⁻¹^2*‖v‖) := by
  have a := native_point hn p h m v (neutralSite n x)
  rwa [readField_at,LinearIsometry.norm_map] at a

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.fiber_site
#print axioms XuGap.MagneticGrid.absorb_color
#print axioms XuGap.MagneticGrid.pointCost_pos
#print axioms XuGap.MagneticGrid.native_point
#print axioms XuGap.MagneticGrid.word_point
