import PsgClaim
import JctEnd
import Recon.Proof.SectorFibres
import Recon.Proof.LorentzFixed
import OneVacuum.Leaf

/-!
# From native matrix elements to one conull set of extreme mixing vacua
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

theorem mean {C : Central T} {F : C.Λ → Sector T} (l : FibreLaws C F) :
    Averages (family C F) := by
  intro w h
  obtain ⟨j,q⟩ := l.value w h
  have v := q Set.univ MeasurableSet.univ
  rw [setIntegral_univ,C.univ] at v
  exact ⟨j,v⟩

theorem pure_fibres (s : LabelSpaces T) (f : Fields T) (r : Relativity T) (o : Locality T)
    {C : Central T} {F : C.Λ → Sector T} (q : FibreLaws C F) : PureFibres C F := by
  have b := mean q
  have y : ∀ᵐ a ∂C.μ, Fields (F a).theory := q.fields.mono fun _ u => u.fields
  have z : ∀ᵐ a ∂C.μ, (F a).U.SpectrumIn forwardCone :=
    spectrum_descends s f b y r.spectrum
  have h := OneVacuum.sectorVacuum T s f r C F q (y.and z)
  have l : ∀ᵐ a ∂C.μ, Locality (F a).theory := locality_descends s f o b y z
  have v : ∀ᵐ a ∂C.μ, Relativity (F a).theory := by
    filter_upwards [y,z,h,q.field_lor] with a m p u g
    exact relativity_of_unique m.vacuum_trans u p g
  refine ⟨⟨q.value,y,v,q.bounded⟩,b,?_⟩
  filter_upwards [y,v,h,l] with a m p u g
  have k := laws m p g
  exact ⟨g,pure k u,SectorSeparable.hilbert k.1 m.field_bound s.dim_finite s.dim_top⟩

theorem sectors : SectorClaim := by
  intro T s t f r o C
  have fixed := Recon.lorentzFixed T s t f o r
  obtain ⟨F,q⟩ := Recon.sectorFibres T s t f r C (fun _ u A v => res_lor f r C fixed u A v)
  exact ⟨F,pure_fibres s f r o q⟩

#print axioms ReconstructedSectors.mean
#print axioms ReconstructedSectors.pure_fibres
#print axioms ReconstructedSectors.sectors
end ReconstructedSectors
