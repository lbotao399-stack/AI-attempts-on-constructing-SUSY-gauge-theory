import SzDetect
import SzFixed
import SzVariance

/-!
# Strong convergence on all smooth vectors is detected on the vacuum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorLimit
variable {T : Theory}

theorem strong_criterion : StrongCriterion := by
  intro T s a E e A p Z q ι F n X h
  constructor
  · intro f v
    obtain ⟨D,c,d⟩ := dual s p
    obtain ⟨Y,r⟩ := lift_exists s a e (mul_poly c p)
    have t := variance s a E e A p D c d Z Y q r h v
    rw [variance_zero s e d q r f,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right,← RCLike.re_eq_complex_re,
      inner_self_eq_norm_sq,sub_self] at t
    exact norm_from_square t
  · intro g
    have t := tendsto_iff_norm_sub_tendsto_zero.mp (g T.Ω)
    simp_rw [vacuum_error s e q] at t
    have u : ‖(A T.Ω : T.H) - Z T.Ω‖ = 0 := tendsto_nhds_unique tendsto_const_nhds t
    rw [sub_eq_zero.mp (norm_eq_zero.mp u),lift_vac s e q]
    exact fixed_proj _

#print axioms SectorLimit.strong_criterion
end SectorLimit
