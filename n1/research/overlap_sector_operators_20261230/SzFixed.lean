import SzLift

/-!
# No variance on the vacuum precisely when its image is invariant
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorLimit
variable {T : Theory}

variable {A D : Module.End ℂ T.U.smooth} {Z Y : T.H →L[ℂ] T.H} {E : T.H → T.U.smooth}

theorem lift_vac (s : Seed T) (e : Projection T E) (q : LiftFor T E A Z) :
    Z T.Ω = (proj T (A T.Ω) : T.H) := lift_action s e q (unit_poly T)

theorem variance_zero (s : Seed T) (e : Projection T E) (d : IsAdj A D)
    (q : LiftFor T E A Z) (r : LiftFor T E (D*A) Y) (f : Fixed T (A T.Ω)) :
    Y = Z.adjoint.comp Z := by
  have t := lift_vac s e r
  have u := lift_vac s e q
  rw [proj_unique e] at q
  obtain ⟨z,k,h,g,_⟩ := q
  obtain ⟨_,_,_,j,_⟩ := r
  have b : z = compOp d := ContinuousLinearMap.ext h
  subst z
  have m := star_lift s k g
  apply separating s _ _ j.1 (product s m.1 g.1)
  rw [t,ContinuousLinearMap.comp_apply,u,same f,m.2 _ f,comp_star,comp_apply,same f]
  rfl

theorem vacuum_error (s : Seed T) (e : Projection T E) (q : LiftFor T E A Z) (x : E4) :
    ‖(shifted T A x T.Ω : T.H) - Z T.Ω‖ = ‖(A T.Ω : T.H) - Z T.Ω‖ := by
  have k : Fixed T (Z T.Ω) := by rw [lift_vac s e q]; exact fixed_proj _
  change ‖(atPoint T x A T.Ω : T.H) - Z T.Ω‖ = _
  rw [at_fixed (T := T) (u := T.Ω) s.vacuum_trans,← LinearIsometryEquiv.norm_map
    (T.U.trans x) ((A T.Ω : T.H) - Z T.Ω),map_sub,k x]

#print axioms SectorLimit.lift_vac
#print axioms SectorLimit.variance_zero
#print axioms SectorLimit.vacuum_error
end SectorLimit
