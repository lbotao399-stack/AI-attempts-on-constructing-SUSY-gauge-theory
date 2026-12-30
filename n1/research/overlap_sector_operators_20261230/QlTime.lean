import QlKernelSmooth
import VcEnd

/-!
# A zero time generator gives a fixed vector by boosts
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

theorem time_fixed (v : T.U.smooth) (h : T.U.P 0 v = 0) : MixedVacuum.Fixed T v := by
  have z : T.U.gen (axis 0) v = 0 := by
    rw [PoincareRep.P,LinearMap.smul_apply,if_pos rfl] at h
    exact (smul_eq_zero.mp h).resolve_left (by simp)
  let f : ℝ → T.H := fun t => T.U.trans (t • axis 0) v
  have b : HasDerivAt f 0 0 := by
    have a := Deriv.orbit_deriv v (axis 0)
    rw [z,Submodule.coe_zero] at a
    exact a
  have c (s : ℝ) : HasDerivAt f 0 s := by
    have q : HasDerivAt f 0 (s-s) := by rwa [sub_self]
    let L := (T.U.trans (s • axis 0)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    have g := L.hasFDerivAt.comp_hasDerivAt s (q.comp_sub_const s s)
    rw [map_zero] at g
    refine g.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    change T.U.trans (t • axis 0) (v : T.H) =
      T.U.trans (s • axis 0) (T.U.trans ((t-s) • axis 0) (v : T.H))
    rw [← T.U.trans_add,← add_smul,add_sub_cancel]
  have j : SpacetimeMixing.Fixed T.U v (axis 0) := by
    intro t
    have m := is_const_of_deriv_eq_zero (fun x => (c x).differentiableAt) (fun x => (c x).deriv) t 0
    simpa only [f,zero_smul,Move.trans_zero] using m
  intro x
  apply all_trans _ x
  intro i
  cases i using Fin.cases with
  | zero => exact j
  | succ k =>
    have p := next_ray T.U j k
    rwa [mix_time] at p

#print axioms ChargeLift.time_fixed
end ChargeLift
