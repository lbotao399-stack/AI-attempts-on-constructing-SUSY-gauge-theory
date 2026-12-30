import SzClaim
import VcEnd

/-!
# The unique lifted compression and its action on the vacuum orbit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorLimit
variable {T : Theory}

variable {A : Module.End ℂ T.U.smooth} {Z Y : T.H →L[ℂ] T.H} {E : T.H → T.U.smooth}

theorem lift_exists (s : Seed T) (a : Graded T) (e : Projection T E) (p : A ∈ localPoly T) :
    ∃ Z, LiftFor T E A Z := by
  obtain ⟨z,k,d⟩ := bounded_compression s a E e A p
  obtain ⟨Z,⟨f,h,_⟩,_⟩ := isometry s z k
  exact ⟨Z,z,k,d,f,h⟩

theorem lift_only (s : Seed T) (p : LiftFor T E A Z) (q : LiftFor T E A Y) : Z = Y := by
  obtain ⟨z,_,k,u,_⟩ := p
  obtain ⟨y,_,g,r,_⟩ := q
  have h : z = y := ContinuousLinearMap.ext (fun v => (k v).trans (g v).symm)
  subst y
  exact lift_unique s u r

theorem lift_action (s : Seed T) (e : Projection T E) (p : LiftFor T E A Z)
    {B : Module.End ℂ T.U.smooth} (b : B ∈ localPoly T) :
    Z (B T.Ω : T.H) = (B (proj T (A T.Ω)) : T.H) := by
  rw [proj_unique e] at p
  obtain ⟨z,_,k,u,_⟩ := p
  refine core s u.1 (omega_mem T) ?_ b
  rw [u.2 _ s.vacuum_trans,k,same (T := T) (v := T.Ω) s.vacuum_trans]

#print axioms SectorLimit.lift_exists
#print axioms SectorLimit.lift_only
#print axioms SectorLimit.lift_action
end SectorLimit
