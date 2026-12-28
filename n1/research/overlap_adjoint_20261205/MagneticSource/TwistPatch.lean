import TwistSeries

/-!
# The flat neighbourhood in fundamental and adjoint coordinates
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 advance fundamental)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite stepVector_opposite opposite_opposite)
open XuGap.ActualNativeTorusWeight (torusShift torusShift_add torusShift_zero)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_one adjoint_mul)
open XuGap.ActualNativeSpinColorLift
variable {n : ℕ} [NeZero n]
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.ActualNativeFinitePath
open XuGap.ActualFiniteSU2OverlapU01 (plaquette)
open scoped Matrix.L2OpNorm

theorem flat_plaquette {A : Config n} (p : A ∈ patch 1 ((n:ℝ)⁻¹^2))
    (x : Site n) (i j : Fin 4) :
    ‖(coverSquare A x i j:Mat)-1‖ ≤ 4*(n:ℝ)⁻¹^2 := by
  have a : unitaryLink 1 = 1 := Units.ext rfl
  have b : coverSquare (1:Config n) x i j = 1 := by simp [coverSquare,a]
  have h := cover_step A 1 _ p x i j
  rw [b] at h
  exact h

theorem flat_loops :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (A : Config n),
      A ∈ patch 1 ((n:ℝ)⁻¹^2) → loops (seam A) (C*(n:ℝ)⁻¹^2) := by
  obtain ⟨c,hc,g⟩ := uniform_color
  refine ⟨c*4,by positivity,?_⟩
  intro n _ A p
  apply from_forward
  intro x i j
  rw [around_forward]
  by_cases ne : i=j
  · subst j
    rw [squareLink,mul_inv_cancel_right,mul_inv_cancel,adjoint_one,colorLift_one,sub_self,norm_zero]
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,color_is_link,
    square_read A x i j ne]
  have t := g (special (coverSquare A x i j) (cover_SU A x i j)) 1 v
  rw [fiber_one] at t
  refine t.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (flat_plaquette p x i j) hc.le

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.flat_plaquette
#print axioms XuGap.MagneticGrid.flat_loops
