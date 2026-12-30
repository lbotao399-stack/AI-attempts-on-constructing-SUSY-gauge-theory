import ClsVacua
import Recon.Proof.TotalFromCharge
import Recon.Proof.LinearDilation
import Recon.Proof.Built
import SchwartzKernel.Pair
import Shell.Charge
import TorusSum.Total
import Shell.Leaf
import RealFlux.Leaf
import WardReal.Leaf
import Recon.Proof.AverageClosed
import Recon.Proof.FluxNonneg
import Recon.Proof.AnalyticMoment
import Recon.Proof.FamilyAnalysis
import Recon.Proof.ScalarStep
import Recon.Proof.RegularKernel
import Recon.Proof.ChargesFromLabels

/-!
# The three closed inputs of the native lattice and coupling-family reductions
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
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit
namespace ReconstructedSectors
variable {T : Theory}

theorem closed_part : LatticeDag.ClosedPart :=
  ⟨Recon.closedLeaves,vacua,SchwartzKernel.constantPair,Shell.localWard,TorusSum.torusSum,
    Shell.shellLimit,RealFlux.fluxAtRealTime,WardReal.wardAtRealTime,Recon.averageClosed⟩

theorem small_closed : LatticeDag.SmallClosed :=
  ⟨Recon.freeFacts,Recon.scalarStep,Recon.regularKernel,Recon.chargesFromLabels,
    Recon.totalFromCharge,Recon.linearDilation⟩

theorem family_closed : LatticeDag.FamilyClosed :=
  ⟨Recon.fluxNonneg,Recon.analyticMoment,Recon.familyAnalysis⟩

#print axioms ReconstructedSectors.closed_part
#print axioms ReconstructedSectors.small_closed
#print axioms ReconstructedSectors.family_closed
end ReconstructedSectors
