import AmProject

/-!
# Positivity at the invariant projection kills a wrong exchange sign
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}


theorem plus_norm {x y : T.H}
    (p : ⟪(proj T x : T.H),x⟫_ℂ = ⟪y,(proj T y : T.H)⟫_ℂ) :
    ‖(proj T x : T.H)‖ = ‖(proj T y : T.H)‖ := by
  rw [← test_proj (fixed_proj x) x,← proj_test (fixed_proj y) y,
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at p
  have k : ‖(proj T x : T.H)‖^2 = ‖(proj T y : T.H)‖^2 := by exact_mod_cast p
  nlinarith [norm_nonneg (proj T x : T.H),norm_nonneg (proj T y : T.H)]

theorem minus_zero {x y : T.H}
    (p : ⟪(proj T x : T.H),x⟫_ℂ = -⟪y,(proj T y : T.H)⟫_ℂ) :
    (proj T y : T.H) = 0 := by
  rw [← test_proj (fixed_proj x) x,← proj_test (fixed_proj y) y,
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at p
  have k : ‖(proj T x : T.H)‖^2 = -‖(proj T y : T.H)‖^2 := by exact_mod_cast p
  apply norm_eq_zero.mp
  nlinarith [sq_nonneg ‖(proj T x : T.H)‖]

#print axioms MixedVacuum.plus_norm
#print axioms MixedVacuum.minus_zero
end MixedVacuum
