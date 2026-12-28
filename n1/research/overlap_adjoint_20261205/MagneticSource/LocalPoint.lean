import LocalSum

/-!
# Point evaluation with an arbitrary splitting radius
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

def colorCost (D : ℝ) :=
  1 + 3*rootGradient + 3*rootGradient*frameCost D*secondMoment + 216*greenPrice*frameCost D*secondMoment

theorem colorCost_pos (p : 0 ≤ D) : 0 < colorCost D := by
  have a := rootGradient_pos
  have b := greenPrice_pos
  have c := frameCost_pos p
  have d := moment_nonneg
  unfold colorCost
  positivity

theorem collect_local {r g f s t u v : ℝ} (a : 0 ≤ r) (b : 0 ≤ g) (c : 0 ≤ f)
    (d : 0 ≤ s) (e : 0 ≤ t) (i : 0 ≤ u) (j : 0 ≤ v) (k : 0 ≤ M) (l : 0 < R) :
    t^2*v + 3*r*(u + f*t^2*v*s) + 24*g*t*(f*(9*R*M+R⁻¹*v)*s) ≤
      (1+3*r+3*r*f*s+216*g*f*s)*(u+t^2*v+R*t*M+R⁻¹*t*v) := by
  set L := u+t^2*v+R*t*M+R⁻¹*t*v
  have h₁ : t^2*v ≤ L := by
    unfold L
    linarith only [i,show 0 ≤ R*t*M by positivity,show 0 ≤ R⁻¹*t*v by positivity]
  have h₂ : u ≤ L := by
    unfold L
    linarith only [show 0 ≤ t^2*v by positivity,
      show 0 ≤ R*t*M by positivity,show 0 ≤ R⁻¹*t*v by positivity]
  have h₃ : 9*R*t*M+R⁻¹*t*v ≤ 9*L := by
    unfold L
    linarith only [i,
      show 0 ≤ t^2*v by positivity,show 0 ≤ R⁻¹*t*v by positivity]
  linear_combination (1+3*r*f*s)*h₁ + (3*r)*h₂ + (24*g*f*s)*h₃

theorem color_point (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops A (D*(n:ℝ)⁻¹^2))
    (m : ℕ) (v : Fields n) (s : 0 < R) (q : 0 ≤ M) (b : ∀ y, ‖readField n v y‖ ≤ M)
    (x : FlatSite n) (j : Fin 3) :
    ‖readField n v x j‖ ≤ colorCost D*(‖word m A (asSite v)‖ + (n:ℝ)⁻¹^2*‖v‖ +
      R*(n:ℝ)⁻¹*M + R⁻¹*(n:ℝ)⁻¹*‖v‖) := by
  let t := localTotal m A x j v
  let u := localColor A x j (word m A (asSite v))
  have e : fullWord (flatSteps n) m (localColor A x j v) =
      u + (t-radialTerm (divideRadial n t)) + radialTerm (divideRadial n t) := by
    unfold t localTotal u
    abel
  have a := mode_point m _ _ _ e
  rw [local_center] at a
  refine a.trans (le_trans ?_ (collect_local rootGradient_pos.le greenPrice_pos.le
    (frameCost_pos p).le moment_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (norm_nonneg _) (norm_nonneg _) q s))
  have r := rootGradient_pos
  have w := greenPrice_pos
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (local_norm A x j v) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (local_norm A x j _) ?_))
      (by positivity))) (mul_le_mul_of_nonneg_left (annulus_error hn p h m x j v s q b) (by positivity))
  rw [radial_remainder]
  exact center_error hn p h m x j v

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.colorCost_pos
#print axioms XuGap.MagneticGrid.collect_local
#print axioms XuGap.MagneticGrid.color_point
