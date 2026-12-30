import QlWord
import QlRows

/-!
# Weak commutation on local tests gives charge intertwining on all smooth vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

variable {A C : Module.End ℂ T.U.smooth} {B : T.H →L[ℂ] T.H}

theorem on_local (s : Seed T) (r : Row T A) (h : Single T B)
    {v u : T.U.smooth} (l : v ∈ T.localVectors) (e : B v = (u : T.H)) :
    B (A v : T.H) = (A u : T.H) := by
  obtain ⟨P,p,rfl⟩ := (vector_iff v).mp l
  obtain ⟨b,f,m⟩ := action s h
  obtain ⟨D,d,j⟩ := varied r p
  have t : P b = u := Subtype.ext ((m P p).symm.trans e)
  rw [← t,j T.Ω s.vacuum_trans,j b f,m D d]

theorem on_smooth (s : Seed T) (r : Row T C) (e : Dual T A C) (h : Single T B)
    {v u : T.U.smooth} (g : B v = (u : T.H)) : B (A v : T.H) = (A u : T.H) := by
  apply total s
  intro P p
  let w := P T.Ω
  have l : w ∈ T.localVectors := (vector_iff w).mpr ⟨P,p,rfl⟩
  let t : T.U.smooth := ⟨_,MixedVacuum.smooth s (star_test s h) w⟩
  have m := on_local s r (star_test s h) l (u := t) rfl
  change ⟪(w : T.H),B (A v : T.H)⟫_ℂ = ⟪(w : T.H),(A u : T.H)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left,e u w,← g]
  change ⟪(t : T.H),(A v : T.H)⟫_ℂ = _
  rw [e v t,← m,ContinuousLinearMap.adjoint_inner_left]

theorem smooth : SmoothClaim := by
  intro T s d B h v
  let u : T.U.smooth := ⟨_,MixedVacuum.smooth s h v⟩
  refine ⟨u,rfl,fun a => ⟨on_smooth s (dotted d a).neg (dual_row d a) h rfl,?_⟩⟩
  have e := on_smooth s (direct d a) (dual_row d a).symm h (v := v) (u := u) rfl
  simpa only [LinearMap.neg_apply,Submodule.coe_neg,map_neg,neg_inj] using e

#print axioms ChargeLift.on_local
#print axioms ChargeLift.on_smooth
#print axioms ChargeLift.smooth
end ChargeLift
