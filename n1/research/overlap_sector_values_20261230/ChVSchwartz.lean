import ChVClaim
import ChVDense
import QlBundle

/-!
# Extend the weak graded commutator from compact tests by translation averaging
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

open GoT.Point

theorem schwartz : SchwartzClaim := by
  intro T d b a V h
  apply LinearMap.ext
  intro v
  apply Move.ext_weak
  intro w
  let L := elt V (T.Q a w) v + elt (T.par V) w (T.Qb a v) + elt (T.δb a V) w v
  obtain ⟨s,C,_,r⟩ := sum_controlled
    (sum_controlled (controlled b V (T.Q a w) v) (controlled b (T.par V) w (T.Qb a v)))
    (controlled b (T.δb a V) w v)
  have z (f : Test) (k : HasCompactSupport f) : L f = 0 := by
    have m := congrArg (fun u : T.U.smooth => ⟪(w : T.H),(u : T.H)⟫_ℂ)
      (ChargeLift.insert_of_variation (d.variation a V f k).2 v)
    simp only [d.star,Submodule.coe_add,inner_add_right] at m
    simp only [L,LinearMap.add_apply,elt_apply,add_assoc,← m,add_neg_cancel]
  have e := detect L s C r z h
  simp only [L,LinearMap.add_apply,elt_apply] at e
  rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,Submodule.coe_sub,
    inner_sub_right,d.star]
  exact sub_eq_iff_eq_add.mpr (neg_eq_iff_add_eq_zero.mpr (by rw [← add_assoc,add_right_comm,e]))

#print axioms ChiralValues.schwartz
end ChiralValues
