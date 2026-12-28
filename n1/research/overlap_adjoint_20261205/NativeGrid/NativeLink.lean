import NativeStep

/-!
# The literal adjoint color lift is unitary on the spinor fiber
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
open Matrix

theorem color_is_link (g : SU2) (u : Fiber) :
    colorLift (adMatrix g) u = fiberAct g u := by
  apply PiLp.ext
  intro j
  rw [colorLift_apply]
  apply PiLp.ext
  intro i
  change (∑ k : Fin 3, adMatrix g j k • u k : XuGap.MagneticSpin947.Spin) i =
    (adMatrix g *ᵥ (fun k => u k i)) j
  simp only [Fin.sum_univ_three,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,mulVec,dotProduct]

theorem native_norm (A : Config n) (x : FlatSite n) (s : Step) :
    ‖nativeStep A x s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_
  intro u
  rw [nativeStep,nativeU,color_is_link,LinearIsometry.norm_map,one_mul]

theorem link_star (g : SU2) :
    star (colorLift (adMatrix g) : Fiber →L[ℂ] Fiber) = colorLift (adMatrix g⁻¹) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    color_is_link,color_is_link]
  conv_lhs => rhs; rw [←fiber_cancel g u]
  rw [LinearIsometry.inner_map_map]

theorem native_star (A : Config n) (x : FlatSite n) (s : Step) :
    star (nativeStep A x s) = nativeStep A (torusShift n x (stepVector s)) (opposite s) := by
  obtain ⟨y,rfl⟩ := (neutralSite n).surjective x
  obtain ⟨t,rfl⟩ := Function.Involutive.surjective turn_square s
  rw [shift_neighbor,←turn_opposite,nativeStep_at,nativeStep_at,carry_reverse,link_star]

theorem native_action (A : Config n) (x : Site n) (s : Step) (v : Fiber) :
    nativeStep A (neutralSite n x) (turnStep s) v = fiberAct (carry A x s) v := by
  rw [nativeStep_at,color_is_link]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.color_is_link
#print axioms XuGap.MagneticGrid.native_norm
#print axioms XuGap.MagneticGrid.link_star
#print axioms XuGap.MagneticGrid.native_star
#print axioms XuGap.MagneticGrid.native_action
