import SelClaim
import ClkEnd

/-!
# All seven clauses of the selected lattice limit before the charge hypotheses
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
namespace ReconstructedSectors
variable {T : Theory}

theorem wightman (h : Fields T) (r : Relativity T) (l : Locality T)
    (q : LabelRotations T) (v : VacuumUnique T) : Wightman T :=
  ⟨r.spectrum,h.vacuum_norm,h.vacuum_trans,r.vacuum_lor,v,h.field_bound,h.field_star,
    h.field_trans,r.field_lor,q.rot_dim,l.local_even,l.local_odd,h.cyclic⟩

theorem read : ReadClaim := by
  intro tr R s G o M b n C F d
  obtain ⟨f,a,u⟩ := d
  have z : ∀ᵐ x ∂C.μ, Fields (F x).theory ∧ (F x).U.SpectrumIn forwardCone :=
    f.fields.and (f.relativity.mono fun _ t => t.spectrum)
  obtain ⟨W,m,t⟩ := tubes b.fields b.relativity.spectrum a z
  refine ⟨⟨f,a,u⟩,events b.fields f,pairing b.fields a f.fields,⟨W,?_⟩,?_⟩
  · refine ⟨?_,m.mono (fun x p k V => p k _),Eventually.of_forall (fun _ => b.onto),
      Eventually.of_forall (fun _ => b.dim),⟨o.star,Eventually.of_forall (fun _ => b.star)⟩,
      (fun V => f.bounded (M.read V)),Eventually.of_forall (fun _ => n)⟩
    obtain ⟨box,k⟩ := s.limit
    refine ⟨box,fun i V g h => ?_⟩
    obtain ⟨p,q⟩ := k i V g h
    obtain ⟨j,e⟩ := t i _ _ (b.continues i V) g h
    rw [b.euclidean i V g h,← e] at q
    exact ⟨p,j,q⟩
  · filter_upwards [f.fields,f.relativity,u] with x h r l
    exact ⟨wightman h r l.1 { b.rotations with } l.2.1.2.1,l.2⟩

#print axioms ReconstructedSectors.wightman
#print axioms ReconstructedSectors.read
end ReconstructedSectors
