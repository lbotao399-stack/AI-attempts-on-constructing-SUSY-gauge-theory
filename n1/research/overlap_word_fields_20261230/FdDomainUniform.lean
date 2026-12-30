import FdDomainRatio
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Uniform convergence of the regularized orbit derivatives in every spacetime direction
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

def orbitRatio (B : T.U.BorelCalculus) (v : T.H) (y : E4) : E4 →L[ℝ] T.H :=
  (((T.U.trans y).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ).comp
    (spatialJet B v)

theorem orbit_ratio_dist (B : T.U.BorelCalculus) (v w : T.H) (y : E4) :
    dist (orbitRatio B v y) (orbitRatio B w y) ≤ 4 * ‖w - v‖ := by
  rw [dist_comm,dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  change ‖T.U.trans y (B.read (ratio x) w) - T.U.trans y (B.read (ratio x) v)‖ ≤ _
  rw [← map_sub,← map_sub,LinearIsometryEquiv.norm_map]
  exact jet_le B x (w-v)

theorem orbit_ratio_limit (B : T.U.BorelCalculus) {u : ℕ → T.H} {v : T.H}
    (h : Tendsto u atTop (𝓝 v)) :
    TendstoUniformly (fun n y => orbitRatio B (u n) y) (orbitRatio B v) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  have a := (tendsto_iff_norm_sub_tendsto_zero.mp h).const_mul (4 : ℝ)
  rw [mul_zero] at a
  filter_upwards [a.eventually (gt_mem_nhds he)] with n hn
  exact fun y => (orbit_ratio_dist B v (u n) y).trans_lt hn

theorem thermal_sequence (B : T.U.BorelCalculus) (v : T.H) :
    Tendsto (fun n : ℕ => B.read (heat (1/((n:ℝ)+1))) v) atTop (𝓝 v) := by
  refine (boundary B v).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    tendsto_one_div_add_atTop_nhds_zero_nat ?_)
  exact Eventually.of_forall fun n => show (0 : ℝ) < 1/((n:ℝ)+1) from by positivity

#print axioms FieldReconstruction.orbitRatio
#print axioms FieldReconstruction.orbit_ratio_dist
#print axioms FieldReconstruction.orbit_ratio_limit
#print axioms FieldReconstruction.thermal_sequence
end FieldReconstruction
