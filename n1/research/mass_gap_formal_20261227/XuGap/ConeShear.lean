import XuGap.ConeStabilizer

/-!
# Positive quadratic forms under a pair of unipotent spin transformations
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {c : ℝ} {J : WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] Y}
    {A B : Module.End ℂ WeylPair}
    (ha : ∀ u, A (A u) = 0) (hb : ∀ z, B (B z) = 0)
    (h : ∀ u z, ‖J (u + A u) (z + B z)‖^2 = c * ‖J u z‖^2)

omit [InnerProductSpace ℂ Y] in
theorem fixed_norm_zero (hc : c ≠ 1) {x : Y} (hx : ‖x‖^2 = c * ‖x‖^2) :
    x = 0 := by
  have e : (c-1)*‖x‖^2 = 0 := by linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hc)))

include ha hb h in
theorem shear_scale (hc : c ≠ 1) (u z : WeylPair) : J u z = 0 := by
  have e : J (A u) (B z) = 0 := by
    apply fixed_norm_zero hc
    simpa only [ha,hb,add_zero] using h (A u) (B z)
  have f : J (A u) z = 0 := by
    apply fixed_norm_zero hc
    simpa only [ha,map_add,e,add_zero] using h (A u) z
  have g : J u (B z) = 0 := by
    apply fixed_norm_zero hc
    simpa only [hb,map_add,LinearMap.add_apply,e,add_zero] using h u (B z)
  apply fixed_norm_zero hc
  simpa only [map_add,LinearMap.add_apply,e,f,g,add_zero] using h u z

theorem two_steps {x y : Y} (hp : ‖x+y‖^2 = ‖x‖^2) (hm : ‖x-y‖^2 = ‖x‖^2) :
    y = 0 := by
  rw [norm_add_sq (𝕜 := ℂ)] at hp
  rw [norm_sub_sq (𝕜 := ℂ)] at hm
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : ‖y‖^2 = 0))

include ha hb h in
theorem shear_difference (u z : WeylPair) : J (A u) z + J u (B z) = 0 := by
  by_cases hc : c = 1
  case neg => rw [shear_scale ha hb h hc,shear_scale ha hb h hc,add_zero]
  subst c
  have e : J (A u) (B z) = 0 := by
    apply two_steps (x := J (A u) z)
    · simpa only [ha,add_zero,map_add,one_mul] using h (A u) z
    simpa only [ha,map_sub,hb,sub_zero,sub_add_cancel,add_zero,one_mul] using
      (h (A u) (z - B z)).symm
  apply two_steps (x := J u z)
  · simpa only [map_add,LinearMap.add_apply,e,add_zero,zero_add,one_mul,add_assoc,
      add_left_comm,add_comm] using h u z
  have r := (h (u - A u) (z - B z)).symm
  simp only [map_sub,ha,hb,sub_zero,sub_add_cancel,one_mul,LinearMap.sub_apply,e] at r
  rw [← r]
  congr 2
  module

#print axioms XuGap.fixed_norm_zero
#print axioms XuGap.shear_scale
#print axioms XuGap.two_steps
#print axioms XuGap.shear_difference

end XuGap
