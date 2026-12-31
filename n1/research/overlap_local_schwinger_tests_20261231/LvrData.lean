import LvlClaim
import DmtData

/-!
# Local tests on the selected limit, before fixing reconstructed data
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace LocalVacuumTests

open GoT GoT.Theory LatticeDag.Sectors LatticeDag.Split LatticeDag.Construct
open LatticeDag.BoundsSplit ReconstructedSectors LatticeGap.Xi LatticeDag.NameList LatticeOpen

open LatticeDag.FieldNodes SourcedLimits LinearJets LatticeDag.RingSplit.FreeModel

open Recon.Quarter

open FrameRotation


open SectorTests

structure LocalInputs (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr)
    (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop
    extends CommonInputs P op D X n o where
  onOpen : ∀ s : Selection P.R, LocalLimits s.S (opsOf op s)

structure LocalRegulated (P : Programme) (op : Selection P.R → Moves) (D : Notes P.tr)
    (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop
    extends LocalInputs P op D X n o where
  massComparison : Ordered.MassComparisonO o.R o.z (o.notes D)
  contact : Ordered.Contact D o

structure LocalZeroMass (P : Programme) (op : Selection P.R → Moves) (D : Notes P.tr)
    (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop
    extends LocalInputs P op D X n o where
  contactZero : Ordered.ContactIsLower (tr := massless P.tr) D.G D.R D.z (Ordered.atZero o.R0) o.z0

def ReturnClaim : Prop :=
  ∀ {P : Programme} {op D X n o}, Energy.Choice P.tr → Grid D → OneMap.Renorm X D →
    ListConditions n → QuarterConditions P.R n → Ordered.Contact D o → Ordered.MassComparisonO o.R o.z (o.notes D) →
    LocalInputs P op D X n o → TurnInputs P op D X n o

def RouteClaim : Prop :=
  ∀ {P : Programme} {op D X n o}, Energy.Choice P.tr → Grid D → OneMap.Renorm X D →
    ListConditions n → QuarterConditions P.R n → Ordered.Contact D o → Ordered.MassComparisonO o.R o.z (o.notes D) →
    LocalInputs P op D X n o → Nonempty (Selection P.R) ∧
      (∃ G t, Theories P op n o G t ∧ AllSectors (withLimit P t)) ∧
      ∀ s : Selection P.R, OnGrid (P.tr.sub s.p s.c s.hp s.hc)

#print axioms LocalVacuumTests.LocalInputs
#print axioms LocalVacuumTests.LocalRegulated
#print axioms LocalVacuumTests.LocalZeroMass
#print axioms LocalVacuumTests.ReturnClaim
#print axioms LocalVacuumTests.RouteClaim
end LocalVacuumTests
