import FreeGradient
import LocalizedWord
import NeutralBox

/-!
# From four localized comparisons to the uniform covariant gradient estimate
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Finset
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.MagneticGammaHermitian947 (gammaLI)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeBandKernel (KOp KOp_weighted_summable KOp_weighted_uniform)
open XuGap.ActualNativeBandOperatorMoments (KOp_summable)
open XuGap.ActualNativeGlobalBand (globalWidth globalWidth_pos)
variable {α β : Type} [Fintype α] [Fintype β]
  {T : Directions (Section α)} {v : Section α} {b : ℝ}
variable {n : ℕ} [NeZero n]

structure FlatWindows (T : Directions (Section α)) (n : ℕ) [NeZero n] where
  view : Bool → Bool → (Section α →ₗ[ℂ] FlatGrid n)
  bound : ∀ i j u, ‖view i j u‖ ≤ ‖u‖
  collect : ∀ u (c : ℝ), 0 ≤ c → (∀ i j, ‖view i j u‖ ≤ c) → ‖u‖ ≤ 4*c
  near : ∀ i j, stepPrice (view i j) T (flatSteps n) (64*(n:ℝ)⁻¹)
  linear : ∀ i j, spinLinear (view i j)

def gradientCost : ℝ :=
  4*(freeCost + 64 + 64*freeCost*secondMoment) + 16*secondMoment + 1

theorem gradient_positive : 0 < gradientCost := by
  have f := freeCost_nonneg
  have m := moment_nonneg
  unfold gradientCost
  positivity

theorem local_gradient (q : FlatWindows T n) (k : ℕ) (u : Section α) (i : Fin 4)
    (a b : Bool) :
    ‖q.view a b (delta (T i) u)‖ ≤
      freeCost*(‖fullWord T k u‖ + 64*(n:ℝ)⁻¹*‖u‖*secondMoment) + 64*(n:ℝ)⁻¹*‖u‖ := by
  let R := q.view a b
  have e := q.near a b
  have p := transfer_word e (by positivity) (q.linear a b) k u
  have m := move_delta e i u
  have w := (norm_le_norm_add_norm_sub (R (fullWord T k u)) (fullWord (flatSteps n) k (R u))).trans
    (add_le_add (q.bound _ _ _) p)
  rw [norm_sub_rev] at m
  refine (norm_le_norm_add_norm_sub (delta (flatSteps n i) (R u)) (R (delta (T i) u))).trans
    (add_le_add ?_ m)
  exact (free_gradient k i _).trans (mul_le_mul_of_nonneg_left w freeCost_nonneg)

theorem global_gradient (q : FlatWindows T n) (k : ℕ) (u : Section α) (i : Fin 4) :
    ‖delta (T i) u‖ ≤ gradientCost * (‖fullWord T k u‖+(n:ℝ)⁻¹*‖u‖) := by
  have f := freeCost_nonneg
  have m := moment_nonneg
  have a := q.collect _ _ (by positivity) (local_gradient q k u i)
  have h1 : 4*freeCost ≤ gradientCost := by
    unfold gradientCost
    nlinarith
  have h2 : 4*(64*freeCost*secondMoment+64) ≤ gradientCost := by
    unfold gradientCost
    linarith
  linarith only [a,mul_le_mul_of_nonneg_right h1 (norm_nonneg (fullWord T k u)),
    mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (n:ℝ)⁻¹*‖u‖)]

theorem word_bounds (q : FlatWindows T n) (e : spinFree T)
    (p : plaquetteCost T (16*(n:ℝ)⁻¹^2)) (k : ℕ) :
    DifferenceBounds T (fullWord T k) gradientCost (n:ℝ)⁻¹ := by
  refine ⟨gradient_positive.le,fun i u => global_gradient q k u i,?_⟩
  intro i u
  have a := commute_word e p (by positivity) k i u
  have f := freeCost_nonneg
  have m := moment_nonneg
  have h : 16*secondMoment ≤ gradientCost := by unfold gradientCost; nlinarith
  linarith only [a,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n:ℝ)⁻¹^2*‖u‖)]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.gradient_positive
#print axioms XuGap.MagneticGrid.local_gradient
#print axioms XuGap.MagneticGrid.global_gradient
#print axioms XuGap.MagneticGrid.word_bounds
