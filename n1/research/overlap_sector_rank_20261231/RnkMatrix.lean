import RnkProbe

/-!
# A left inverse on the finite reading matrix suffices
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

open LatticeGap.Xi LatticeDag.NameList LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → LatticeDag.Construct.Moves}
    {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

open Module LatticeDag.RingSplit

theorem inverse_readings (h : FreeReadings) : FreeIndependent := by
  classical
  intro n
  obtain ⟨F,b,s,c,r⟩ := h n
  refine ⟨F,fun u hu => ?_⟩
  have t := (free_probes n _).mpr hu
  apply b.repr.injective
  rw [map_zero]
  ext i
  let L : freeM.X n →ₗ[ℂ] ℂ := ∑ j : ↥s, c i j • ((readFree n j.val).comp F)
  have e : L = (Finsupp.lapply i).comp b.repr.toLinearMap := by
    apply b.ext
    intro j
    change L (b j) = b.repr (b j) i
    simpa only [L,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul,
      Basis.repr_self,Finsupp.single_apply] using r i j
  change ((Finsupp.lapply i).comp b.repr.toLinearMap) u = 0
  rw [← e]
  simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,t,smul_zero,
    Finset.sum_const_zero]

theorem free_readings : FreeReadingClaim := by
  have e : FreeIndependent ↔ FreeReadings := ⟨finite_readings,inverse_readings⟩
  refine ⟨e,?_⟩
  intro P E sel l c f h fr
  exact (free_counts sel l c f h fr).2.trans e

#print axioms SourcedLimits.inverse_readings
#print axioms SourcedLimits.free_readings
end SourcedLimits
