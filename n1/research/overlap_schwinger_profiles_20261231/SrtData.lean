import SsmClaim
import DmtData

/-!
# The input on the selected Schwinger functional, before the Euclidean kernels
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SmoothProfiles

open GoT GoT.Theory LatticeDag.Sectors LatticeDag.Split LatticeDag.Construct
open LatticeDag.BoundsSplit ReconstructedSectors LatticeGap.Xi LatticeDag.NameList LatticeOpen

open LatticeDag.FieldNodes SourcedLimits LinearJets LatticeDag.RingSplit.FreeModel

open Recon.Quarter

open FrameRotation


open SectorTests

structure SmearInputs (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr)
    (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop
    extends CommonInputs P op D X n o where
  schwinger : ∀ s : Selection P.R, Measurements s.S (opsOf op s)

structure SmearRegulated (P : Programme) (op : Selection P.R → Moves) (D : Notes P.tr)
    (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop
    extends SmearInputs P op D X n o where
  massComparison : Ordered.MassComparisonO o.R o.z (o.notes D)
  contact : Ordered.Contact D o

structure SmearZeroMass (P : Programme) (op : Selection P.R → Moves) (D : Notes P.tr)
    (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop
    extends SmearInputs P op D X n o where
  contactZero : Ordered.ContactIsLower (tr := massless P.tr) D.G D.R D.z (Ordered.atZero o.R0) o.z0

def ReturnClaim : Prop :=
  ∀ {P : Programme} {op D X n o}, Energy.Choice P.tr → Grid D → OneMap.Renorm X D →
    ListConditions n → QuarterConditions P.R n → Ordered.Contact D o → Ordered.MassComparisonO o.R o.z (o.notes D) →
    SmearInputs P op D X n o → TurnInputs P op D X n o

def RouteClaim : Prop :=
  ∀ {P : Programme} {op D X n o}, Energy.Choice P.tr → Grid D → OneMap.Renorm X D →
    ListConditions n → QuarterConditions P.R n → Ordered.Contact D o → Ordered.MassComparisonO o.R o.z (o.notes D) →
    SmearInputs P op D X n o → Nonempty (Selection P.R) ∧
      (∃ G t, Theories P op n o G t ∧ AllSectors (withLimit P t)) ∧
      ∀ s : Selection P.R, OnGrid (P.tr.sub s.p s.c s.hp s.hc)

#print axioms SmoothProfiles.SmearInputs
#print axioms SmoothProfiles.SmearRegulated
#print axioms SmoothProfiles.SmearZeroMass
#print axioms SmoothProfiles.ReturnClaim
#print axioms SmoothProfiles.RouteClaim
end SmoothProfiles
