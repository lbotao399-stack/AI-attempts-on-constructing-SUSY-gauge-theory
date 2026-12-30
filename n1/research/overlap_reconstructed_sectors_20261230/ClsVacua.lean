import TenEnd
import LatticeDag.Split.Root
import Recon.Proof.LorentzFixed
import Recon.Proof.CentralMeasure
import Recon.Proof.SectorFibres
import Recon.Proof.TubeFunction
import SectorCharge.Leaf
import OneVacuum.Leaf
import SectorRoot.Leaf
import PointForm.Product
import PointForm.Field
import LimitForm.Leaf
import SchwartzKernel.Leaves

/-!
# All twelve vacuum and sector statements on the native definitions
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

theorem vacua : LatticeDag.VacuaLeaves :=
  ⟨Recon.lorentzFixed,Recon.centralMeasure,Recon.sectorFibres,SectorCharge.sectorCharges,
    OneVacuum.sectorVacuum,SectorRoot.localization,PointForm.productsConverge,PointForm.fieldAtPoint,
    LimitForm.limitFormBounded,SchwartzKernel.jointSmearing,SchwartzKernel.productsDense,
    Recon.tubeFunction⟩

#print axioms ReconstructedSectors.vacua
end ReconstructedSectors
