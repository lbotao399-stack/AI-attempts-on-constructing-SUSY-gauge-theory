import ChVProjection
import ChVSign

/-!
# Inserting the invariant projection after one field
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

theorem closed_field (d : ChargeLift.Data T) (b : SectorValue.EnergyBound T)
    {V : T.L} (c : Chiral T V) (h : Test) {u : T.U.smooth} (k : Closed T u) :
    Closed T (T.field V h u) := by
  intro a
  change (T.Qb a * T.field V h) u = 0
  rw [commute d b c,Module.End.mul_apply,k,map_zero]

theorem ward (d : ChargeLift.Data T) {V : T.L} {h : Test} (e : Exchange T V h)
    {w : T.U.smooth} (k : Fixed T w) (a : Fin 2) (u : T.U.smooth) :
    ⟪(w : T.H),(T.field V h (T.Qb a u) : T.H)⟫_ℂ = 0 := by
  change ⟪(w : T.H),((T.field V h * T.Qb a) u : T.H)⟫_ℂ = 0
  rw [e,Module.End.mul_apply,d.star,(ChargeLift.kills d w k a).1,Submodule.coe_zero,
    inner_zero_left,neg_zero]

theorem step (s : Seed T) (d : ChargeLift.Data T) (n : T.a ≠ 0)
    {E : T.H → T.U.smooth} (p : Projection T E)
    {z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)} (q : SectorValue.Values T E z)
    {V : T.L} {h : Test} (e : Exchange T V h) {u : T.U.smooth} (k : Closed T u) :
    (E (T.field V h u) : T.H) = (∫ x, h x) • z V (E u) := by
  have t : E (E u) = E u := by
    rw [proj_unique p]
    exact Subtype.ext (VacuumCorner.self (fixed_proj _))
  rw [← q,t]
  apply fixed_eq (p _).1 (p _).1
  intro y hy
  rw [(p _).2 y hy,(p _).2 y hy]
  let w : T.U.smooth := ⟨y,smooth_fixed hy⟩
  let g := Deriv.cj h
  have r := s.field_star V h g (fun x => rfl)
  change ⟪(w : T.H),(T.field V h u : T.H)⟫_ℂ =
    ⟪(w : T.H),(T.field V h (E u) : T.H)⟫_ℂ
  rw [r,r]
  refine projection s d n E p u k _ ?_
  intro a v
  rw [← r]
  exact ward d e hy a v

#print axioms ChiralValues.closed_field
#print axioms ChiralValues.ward
#print axioms ChiralValues.step
end ChiralValues
