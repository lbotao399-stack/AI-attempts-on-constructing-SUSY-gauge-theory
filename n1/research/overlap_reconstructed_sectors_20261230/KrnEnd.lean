import KrnClaim
import SglEnd
import Recon.Proof.OrderedKernel

/-!
# Recover smooth ordered kernels from the original fields before forming any limits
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

variable {P : Programme} {op : Selection P.R → LatticeDag.Construct.Moves}
    {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem with_kernel (d : ReflectionData P op D X o) : OrderedData P op D X o := by
  have tr := LatticeMove.gridTranslation_raw D d.grid
  have b := bounds_of_ordered d.renorm ⟨d.grid,tr⟩ d.contact d.filled d.reflection d.mass
  have sm := seamTranslation_of_raw d.grid (LatticeMove.seamTranslation_raw D d.grid)
    d.renorm.shift.translation
  have w := wordRotation_of_ordered (near_of_ordered d.renorm d.contact d.many d.mass) d.turns
  exact ⟨d.grid,d.renorm,d.contact,d.filled,d.reflection,d.many,d.mass,d.turns,
    Recon.orderedKernel b sm (Recon.latticeTranslation P.R) w⟩

theorem with_kernel_family (g : Grid D) (d : LatticeEstimates P op D X n o) :
    LatticeInputs P op D X n o :=
  ⟨d.renorm,d.list,d.contact,d.filled,d.reflection,d.many,d.mass,d.rotation,
    fun c b => (with_kernel (P := P) (op := op) (o := o)
      ⟨g,d.renorm,d.contact,d.filled,d.reflection,d.many,d.mass,d.rotation c b⟩).kernel,
    d.flux,d.ward,d.pair,d.periodic⟩

theorem reflection : ReflectionClaim := by
  intro P op D X o d
  exact ordered_data (with_kernel d)

theorem joint : JointClaim := by
  intro P op D X n o c g d
  exact construct c g (with_kernel_family g d)

theorem smooth : SmoothClaim := by
  intro fam j l K lat hK S C₁ h0 hI W form h Q cond rest
  refine single lat hK S h0 hI form h cond fun δ hδ hQ p c hp hc ch lower => ?_
  obtain ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,d,r⟩ := rest δ hδ hQ p c hp hc ch lower
  have ex : ExplicitLattice P.tr j _ :=
    ExplicitLattice.of_massless e (((lat.explicit δ).sub hp hc).sub hp' hc')
  exact ⟨P,p',c',hp',hc',e,op,D,X,n,o,b,with_kernel_family (ex.grid b) d,r⟩

#print axioms SourcedLimits.with_kernel
#print axioms SourcedLimits.with_kernel_family
#print axioms SourcedLimits.reflection
#print axioms SourcedLimits.joint
#print axioms SourcedLimits.smooth
end SourcedLimits
