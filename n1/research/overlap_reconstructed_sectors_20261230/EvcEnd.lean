import EvcClaim
import KrnEnd
import CptwEnd

/-!
# Conditional existence for explicit lattices from countable central event tests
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
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit ReconstructedSectors
namespace SourcedLimits
variable {T : Theory}

open LatticeGap.Xi LatticeDag.NameList
open LatticeDag.RingSplit.FreeModel (freeM)

theorem detection : DetectionClaim := by
  intro P E h
  obtain ⟨l,_,c,_,_,z,v⟩ := h
  have j (s : Selection P.R) (C : Central (P.limit s).T) :
      (GridTests C ↔ FiniteTests C) ∧ (GridTests C ↔ Observable C) := by
    have b := Recon.builtLattice P E l c s
    obtain ⟨F,f⟩ := sectors b.spaces b.rotations b.fields b.relativity b.locality C
    exact grids b.spaces b.fields C ⟨F,f.1⟩
  constructor
  · intro s C
    have e := (j s C).1.trans ((z s).2 C).symm
    exact ⟨e,(j s C).2.symm.trans e⟩
  rintro ⟨s,C,q⟩
  exact v ⟨s,C,(j s C).1.mp q⟩

theorem cells : CellClaim := by
  intro fam j l K lat hK S C₁ h0 hI W form h Q cond rest
  obtain ⟨B,w,a⟩ := Energy.familyLeaves_of_core S h0 hI
    (h.core lat hK form Recon.partitionHolomorphic) family_closed.flux family_closed.moment
    family_closed.analysis
  obtain ⟨δ,hδ,hQ,p,hp,ch,lower⟩ := Energy.choice_of_leaves a cond
  obtain ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,d,r⟩ :=
    rest δ hδ hQ p B.c hp B.mono ch (w ▸ lower)
  have ex : ExplicitLattice P.tr j _ :=
    ExplicitLattice.of_massless e (((lat.explicit δ).sub hp B.mono).sub hp' hc')
  obtain ⟨_,G,sw,_,k⟩ := joint (choice_of_massless e (ch.sub hp' hc')) (ex.grid b) d
  obtain ⟨t,c,m,u,v⟩ := k (r.points G sw)
  obtain ⟨h',q⟩ := r.limits G sw t c m u
  have proof := v h'
  exact (detection proof).2 (q proof.2.2.2.1 proof.2.2.2.2.1)

#print axioms SourcedLimits.detection
#print axioms SourcedLimits.cells
end SourcedLimits
