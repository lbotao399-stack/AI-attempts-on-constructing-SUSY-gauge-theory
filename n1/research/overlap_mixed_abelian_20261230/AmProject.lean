import AmFixSpace
import AmFixed

/-!
# Fixed vector projection in the original smooth domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

def proj (T : Theory) (x : T.H) : T.U.smooth :=
  ⟨(proj_exists T x).choose,smooth_fixed (proj_exists T x).choose_spec.1⟩

theorem fixed_proj (x : T.H) : Fixed T (proj T x) := (proj_exists T x).choose_spec.1

theorem test_proj {u : T.H} (hu : Fixed T u) (x : T.H) :
    ⟪u,(proj T x : T.H)⟫_ℂ = ⟪u,x⟫_ℂ := (proj_exists T x).choose_spec.2 _ hu

theorem proj_test {u : T.H} (hu : Fixed T u) (x : T.H) :
    ⟪(proj T x : T.H),u⟫_ℂ = ⟪x,u⟫_ℂ := by
  simpa only [inner_conj_symm] using congrArg conj (test_proj hu x)

theorem fixed_eq {u v : T.H} (hu : Fixed T u) (hv : Fixed T v)
    (h : ∀ w, Fixed T w → ⟪w,u⟫_ℂ = ⟪w,v⟫_ℂ) : u = v := by
  have d : Fixed T (u-v) := by intro x; rw [map_sub,hu,hv]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (show ⟪u-v,u-v⟫_ℂ = 0 by rw [inner_sub_right,h _ d,sub_self]))

theorem proj_norm (x : T.H) : ‖(proj T x : T.H)‖ ≤ ‖x‖ := by
  by_cases h : (proj T x : T.H) = 0
  · simp [h]
  have hpos := norm_pos_iff.mpr h
  apply le_of_mul_le_mul_left _ hpos
  have z : ‖(proj T x : T.H)‖ * ‖(proj T x : T.H)‖ =
      ‖⟪(proj T x : T.H),(proj T x : T.H)⟫_ℂ‖ := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [pow_two]
  rw [z,test_proj (fixed_proj x)]
  exact norm_inner_le_norm _ _

#print axioms MixedVacuum.proj
#print axioms MixedVacuum.fixed_proj
#print axioms MixedVacuum.test_proj
#print axioms MixedVacuum.proj_test
#print axioms MixedVacuum.fixed_eq
#print axioms MixedVacuum.proj_norm
end MixedVacuum
