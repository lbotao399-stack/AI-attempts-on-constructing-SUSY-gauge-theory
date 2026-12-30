import PsgCharge
import Recon.Proof.Built
import Recon.Proof.CentralMeasure

/-!
# A reconstructed theory, its central measure and its extreme sectors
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

theorem disintegration : LatticeGap.Disintegration := by
  intro T s t _ o
  obtain ⟨C⟩ := Recon.centralMeasure T s o.fields o.locality o.relativity
  obtain ⟨F,_,d⟩ := charged s t o C
  exact ⟨family C F,d⟩

theorem result {S G o M} (h : Built S G o M) : Result M.T := by
  have k := laws h.fields h.relativity h.locality
  obtain ⟨d,v⟩ := model h.spaces k
  exact ⟨k,d,v,Recon.centralMeasure _ h.spaces h.fields h.locality h.relativity,
    sectors h.spaces h.rotations h.fields h.relativity h.locality,
    fun c w => charged h.spaces h.rotations ⟨h.fields,h.locality,h.relativity,c,w⟩⟩

theorem build : BuiltClaim := by
  intro S G o h
  obtain ⟨M,k⟩ := Recon.built S G o h
  exact ⟨M,k,result k⟩

theorem lattice : LatticeClaim := by
  intro P E h
  constructor
  · intro s
    exact build s.S (E.G s) (E.o s) ⟨h.points s,h.trans s,h.rot s,h.der s,h.refl s,h.bound s⟩
  · intro c s
    have k := Recon.builtLattice P E h c s
    exact ⟨k,result k⟩

#print axioms ReconstructedSectors.disintegration
#print axioms ReconstructedSectors.result
#print axioms ReconstructedSectors.build
#print axioms ReconstructedSectors.lattice
end ReconstructedSectors
