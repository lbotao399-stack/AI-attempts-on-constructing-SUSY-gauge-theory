import ResStrong

/-!
# Only the selected mixture needs zero energy for this implication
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

theorem of_programme : FromProgrammeClaim := by
  intro P E l f c eq sf sus mul an st cu ro ex ri nz s e
  have b := Recon.builtLattice _ _ l c s
  have n := nullFields_of_leaves l Recon.closedLeaves c f s
  obtain ⟨V,ξ,y⟩ := ri s e
  obtain ⟨a,h⟩ := sus s e
  have d : Dynamics (P.limit s).T :=
    ⟨a,h,mul s e,an s e,st s e,cu s e,ro s e,ex s e,V,ξ,y,nz s e V ξ y⟩
  have j : NumericalTest (P.limit s).T := fun D k =>
    (fieldsInSectors_of_leaves l Recon.closedLeaves c eq sf s e D k).mono fun _ t => t.1
  have q := strong s b n d j
  obtain ⟨C⟩ := Recon.centralMeasure _ b.spaces b.fields b.locality b.relativity
  obtain ⟨F,G,_,_,v,u⟩ := q C
  have r : LatticeGap.Existence :=
    ⟨_,P.R.sub s.p s.c s.hp s.hc,asVacua (P.limit s) C F G,v,u.mono fun _ x =>
      ⟨x.2.1,x.2.2.1⟩⟩
  exact ⟨q,r,LatticeGap.final_of_existence r⟩

#print axioms ReconstructedSectors.of_programme
end ReconstructedSectors
