import PuOpen

/-!
# The invariant subspace is cyclic under the weak commutant
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorPurity
variable {T : Theory}

theorem fixed_from_lifts (s : Seed T) (a : Graded T)
    (k : ∀ A ∈ localPoly T, ∃ r : ℂ, (proj T (A T.Ω) : T.H) = r • (T.Ω : T.H)) :
    SpacetimeMixing.Unique T.U (T.Ω : T.H) := by
  intro u h
  let M := Submodule.span ℂ {(T.Ω : T.H)}
  have m : IsClosed (M : Set T.H) := M.closed_of_finiteDimensional
  change u ∈ (M : Set T.H)
  rw [← m.closure_eq]
  refine Metric.mem_closure_iff.mpr ?_
  intro ε he
  obtain ⟨A,p,b⟩ := (MixedVacuum.compressed s a _ (canonical T)).2.2 u h ε he
  obtain ⟨r,d⟩ := k A p
  refine ⟨(proj T (A T.Ω) : T.H),Submodule.mem_span_singleton.mpr ⟨r,d.symm⟩,?_⟩
  rwa [dist_comm,dist_eq_norm]

theorem lift_vac {A : Module.End ℂ T.U.smooth} {Z : T.H →L[ℂ] T.H}
    (s : Seed T) (l : SectorLimit.LiftFor T (proj T) A Z) :
    Z T.Ω = (proj T (A T.Ω) : T.H) :=
  SectorLimit.lift_action s (canonical T) l (unit_poly T)

theorem scalar_fixed (s : Seed T) (a : Graded T) (q : Scalar T) :
    SpacetimeMixing.Unique T.U (T.Ω : T.H) := by
  apply fixed_from_lifts s a
  intro A p
  obtain ⟨Z,k⟩ := SectorLimit.lift_exists s a (canonical T) p
  have h := lift_vac s k
  obtain ⟨_,_,_,l,_⟩ := k
  obtain ⟨c,rfl⟩ := q Z l.1
  exact ⟨c,h.symm⟩

theorem fixed_scalar (s : Seed T)
    (q : SpacetimeMixing.Unique T.U (T.Ω : T.H)) : Scalar T := by
  intro B h
  obtain ⟨c,r⟩ := Submodule.mem_span_singleton.mp
    (q _ (sent s h (x := (T.Ω : T.H)) s.vacuum_trans))
  exact ⟨c,MixedVacuum.separating s B _ h
    (multiple s c) r.symm⟩

#print axioms SectorPurity.fixed_from_lifts
#print axioms SectorPurity.lift_vac
#print axioms SectorPurity.scalar_fixed
#print axioms SectorPurity.fixed_scalar
end SectorPurity
