import XuGap.SharpLowClamp

/-!
# Uniform solve on the entire finite domain
-/

noncomputable section
open LinearMap
namespace XuGap.SharpLow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {c : ℝ} (hc : 0 < c) (hc' : c < 1) (W : E →ₗ[ℂ] E)

theorem cap_fixed (x : E) (h : clamp c W x = x) (h₀ : 0 < c) (h₁ : c < 1) : x = 0 := by
  by_contra h'
  have hu := cap W h₀ x
  rw [h] at hu
  exact (not_lt.mpr hu) (by simpa using mul_lt_mul_of_pos_right h₁ (norm_pos_iff.mpr h'))

include hc hc' in
theorem cap_injective : Function.Injective ((LinearMap.id : E →ₗ[ℂ] E) - clamp c W) := by
  intro x y h
  apply sub_eq_zero.mp
  apply cap_fixed W _ _ hc hc'
  have hz : ((LinearMap.id : E →ₗ[ℂ] E) - clamp c W) (x-y) = 0 := by rw [map_sub,h,sub_self]
  change x - y - clamp c W (x-y) = 0 at hz
  exact (sub_eq_zero.mp hz).symm

def solve (hc : 0 < c) (hc' : c < 1) (W : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  (LinearEquiv.ofInjectiveEndo _ (cap_injective hc hc' W)).symm.toLinearMap

theorem solve_equation (v : E) :
    solve hc hc' W v - clamp c W (solve hc hc' W v) = v :=
  (LinearEquiv.ofInjectiveEndo _ (cap_injective hc hc' W)).apply_symm_apply v

theorem solve_iff (v w : E) :
    solve hc hc' W v = w ↔ w - clamp c W w = v := by
  constructor
  · rintro rfl
    exact solve_equation hc hc' W v
  · intro h
    apply cap_injective hc hc' W
    exact (solve_equation hc hc' W v).trans h.symm

#print axioms XuGap.SharpLow.cap_fixed
#print axioms XuGap.SharpLow.cap_injective
#print axioms XuGap.SharpLow.solve
#print axioms XuGap.SharpLow.solve_equation
#print axioms XuGap.SharpLow.solve_iff

end XuGap.SharpLow
