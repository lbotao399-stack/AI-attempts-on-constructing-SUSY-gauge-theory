import AvgClaim
import PointForm.Field
import PointForm.Product
import SectorRoot.Leaf
import LimitForm.Leaf
import Board.Final
import LatticeMove.Seam
import TorusSum.Total
import Shell.Leaf
import Shell.Charge
import SchwartzKernel.Pair

/-!
# Applying native estimates and transfer lemmas without changing the statements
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

theorem expansion : LatticeGap.SectorExpansion :=
  sectorExpansion_of_leaves SectorRoot.localization PointForm.productsConverge PointForm.fieldAtPoint
    LimitForm.limitFormBounded

theorem auxiliary : LatticeGap.Xi.AuxiliaryTransfer :=
  LatticeDag.Xi.auxiliaryTransfer_of_leaves SchwartzKernel.constantPair Shell.localWard
    TorusSum.torusSum Shell.shellLimit

theorem facts : FactsClaim := by
  intro P E z D b t a h r u g i m
  have l : LatticeLeaves P E D :=
    ⟨h,r,u,g,i,LatticeMove.seamTranslation_raw D b.grid,m,Board.chessboard P E⟩
  exact l.facts b t a

#print axioms ReconstructedSectors.expansion
#print axioms ReconstructedSectors.auxiliary
#print axioms ReconstructedSectors.facts
end ReconstructedSectors
