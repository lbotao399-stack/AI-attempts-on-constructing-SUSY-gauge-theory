import PsdClaim
import AmWeak
import AmAxis

/-!
# A relatively compact translation orbit is fixed
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ParitySectors

variable {T : Theory} {v : T.H} {p : Bool}

theorem orbit_limit {Z : ℕ → E4} (h : Tendsto (fun j => ‖Z j‖) atTop atTop)
    (w : T.H) (a : Tendsto (fun j => T.U.trans (Z j) v) atTop (𝓝 w)) :
    ∀ x, T.U.trans x v = v := by
  have e : w = (proj T v : T.H) := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_right]
    apply sub_eq_zero.mpr
    exact tendsto_nhds_unique (tendsto_const_nhds.inner a) (move_limit T v _ h)
  have f : ∀ x, T.U.trans x w = w := by rw [e]; exact fixed_proj v
  have z : Tendsto (fun _ : ℕ => ‖v-w‖) atTop (𝓝 0) := by
    have b := (a.sub (tendsto_const_nhds (x := w))).norm
    rw [sub_self,norm_zero] at b
    exact b.congr fun j => by
      change ‖T.U.trans (Z j) v - w‖ = ‖v-w‖
      exact (congrArg norm (by rw [map_sub,f] : T.U.trans (Z j) (v-w) =
        T.U.trans (Z j) v - w)).symm.trans ((T.U.trans (Z j)).norm_map _)
  rw [sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds z))]
  exact f

theorem small_orbit : SmallOrbitClaim := by
  intro T D d v h
  letI : FiniteDimensional ℂ D := d
  letI : ProperSpace D := FiniteDimensional.proper ℂ D
  let u : ℕ → D := fun j => ⟨T.U.trans (ray j) v,h _⟩
  obtain ⟨z,_,φ,hφ,c⟩ := (isCompact_closedBall (0 : D) ‖v‖).tendsto_subseq
    (x := u) (fun j => by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact le_of_eq ((T.U.trans (ray j)).norm_map v))
  exact orbit_limit (Z := fun j => ray (φ j))
    (ray_norm.comp (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)) z
    (continuous_subtype_val.continuousAt.tendsto.comp c)

#print axioms ParitySectors.orbit_limit
#print axioms ParitySectors.small_orbit
end ParitySectors
