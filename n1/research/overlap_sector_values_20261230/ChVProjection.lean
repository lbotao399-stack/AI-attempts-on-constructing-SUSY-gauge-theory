import ChVShift
import ChVTrace

/-!
# A constant time coefficient equals its weak limit on the invariant subspace
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

theorem time_constant (s : Seed T) (d : ChargeLift.Data T) (n : T.a ≠ 0)
    {w : T.H} (k : ∀ a (u : T.U.smooth), ⟪w,(T.Qb a u : T.H)⟫_ℂ = 0)
    {v : T.U.smooth} (h : Closed T v) (t : ℝ) :
    ⟪w,T.U.trans (t • axis 0) v⟫_ℂ = ⟪w,(v : T.H)⟫_ℂ := by
  let F : ℝ → ℂ := fun r => ⟪w,T.U.trans (r • axis 0) v⟫_ℂ
  have a (r : ℝ) : HasDerivAt F 0 r := by
    let u := T.U.move (r • axis 0) v
    let A := (innerSL ℂ w).restrictScalars ℝ
    have b := A.hasFDerivAt.comp_hasDerivAt 0 (Deriv.orbit_deriv u (axis 0))
    have m : A (T.U.gen (axis 0) u : T.H) = 0 := time_zero d n k (closed_move s d h _)
    rw [m] at b
    have c : HasDerivAt (fun x : ℝ => A (T.U.trans (x • axis 0) u)) 0 (r-r) := by
      rw [sub_self]
      exact b
    refine (c.comp_sub_const r r).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    change ⟪w,T.U.trans (y • axis 0) v⟫_ℂ =
      ⟪w,T.U.trans ((y-r) • axis 0) (T.U.trans (r • axis 0) v)⟫_ℂ
    rw [← T.U.trans_add,← add_smul,sub_add_cancel]
  have e := is_const_of_deriv_eq_zero (fun r => (a r).differentiableAt) (fun r => (a r).deriv) t 0
  simpa only [F,zero_smul,Move.trans_zero] using e

theorem projection : ProjectionClaim := by
  intro T s d n E p v h w k
  rw [proj_unique p]
  have r : Tendsto (fun t : ℝ => ‖t • axis 0‖) atTop atTop := by
    refine tendsto_atTop_mono (f := fun t : ℝ => t) ?_ tendsto_id
    intro t
    simpa [norm_smul,axis,Real.norm_eq_abs] using le_abs_self t
  have e := move_limit T (v : T.H) w r
  simp only [time_constant s d n k h] at e
  exact tendsto_nhds_unique tendsto_const_nhds e

#print axioms ChiralValues.time_constant
#print axioms ChiralValues.projection
end ChiralValues
