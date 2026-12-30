import FdHeatError

/-!
# The orbit of a heat-regularized vector is infinitely differentiable
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue ChiralValues
namespace FieldReconstruction
variable {T : Theory}

def orbitJet (B : T.U.BorelCalculus) {t : ℝ} (h : 0 < t) (v : T.H) (y : E4) :
    E4 →L[ℝ] T.H :=
  (((T.U.trans y).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ).comp
    (derivative B h v)

theorem orbit_deriv (B : T.U.BorelCalculus) {t : ℝ} (h : 0 < t) (v : T.H) (y : E4) :
    HasFDerivAt (fun x => T.U.trans x (B.read (heat t) v)) (orbitJet B h v y) y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  let C := 3 * (4 * (t/2)⁻¹)^2 * ‖v‖
  have z : Tendsto (fun x : E4 => C * ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_const.mul continuous_norm :
      Continuous (fun x : E4 => C * ‖x‖)).tendsto 0)
  filter_upwards [z.eventually (gt_mem_nhds hc)] with x hx
  change ‖T.U.trans (y+x) (B.read (heat t) v) - T.U.trans y (B.read (heat t) v) -
    T.U.trans y (derivative B h v x)‖ ≤ _
  rw [T.U.trans_add,← map_sub,← map_sub,LinearIsometryEquiv.norm_map]
  refine (translation_error B h v x).trans ?_
  change C * ‖x‖ ^ 2 ≤ c * ‖x‖
  rw [pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt hx) (norm_nonneg x)

theorem regular_orbit (B : T.U.BorelCalculus) (n : ℕ) :
    ∀ t : ℝ, 0 < t → ∀ v : T.H, ContDiff ℝ n fun x => T.U.trans x (B.read (heat t) v) := by
  induction n with
  | zero => exact fun _ _ _ => contDiff_zero.mpr (T.U.trans_continuous _)
  | succ n ih =>
    intro t h v
    push_cast
    refine contDiff_succ_iff_fderiv.mpr
      ⟨fun x => (orbit_deriv B h v x).differentiableAt,by simp,?_⟩
    refine contDiff_clm_apply_iff.mpr fun e => ?_
    simp only [(orbit_deriv B h v _).fderiv]
    change ContDiff ℝ n (fun x => T.U.trans x (B.read (slope t e) v))
    rw [split_slope B h e v]
    exact ih _ (half_pos h) _

theorem heat_smooth (B : T.U.BorelCalculus) {t : ℝ} (h : 0 < t) (v : T.H) :
    B.read (heat t) v ∈ T.U.smooth :=
  contDiff_infty.mpr fun n => regular_orbit B n t h v

def warm (B : T.U.BorelCalculus) {t : ℝ} (h : 0 < t) : T.H →ₗ[ℂ] T.U.smooth :=
  (B.read (heat t)).toLinearMap.codRestrict T.U.smooth (heat_smooth B h)

#print axioms FieldReconstruction.orbitJet
#print axioms FieldReconstruction.orbit_deriv
#print axioms FieldReconstruction.regular_orbit
#print axioms FieldReconstruction.heat_smooth
#print axioms FieldReconstruction.warm
end FieldReconstruction
