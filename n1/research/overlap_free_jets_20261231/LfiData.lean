import LfiClaim

/-!
# The residual data without a field-equation or rank input
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

open GoT GoT.Theory LatticeDag.Sectors LatticeDag.Split LatticeDag.Construct
open LatticeDag.BoundsSplit ReconstructedSectors LatticeGap.Xi LatticeDag.NameList LatticeOpen

structure JetInputs (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  -- 1. size of correlation functions on the large torus
  filledCells : Ordered.FilledCellsO (o.notes D)
  manyFields : Ordered.ManyFieldsO (o.notes D)
  reflectionPositive : Ordered.ReflectionPositiveO (o.notes D)
  -- 3. the fields: derivatives and rotations
  derivatives : ∀ G, Words P op o G → FieldNodes.Derivatives P ⟨opsOf op, G⟩
  wordRotation : Energy.Choice P.tr → Energy.BoxFlux P n → WordRotationO P o.R (opsOf op)
  rotationsOnLabels : ∀ G, Words P op o G → Energy.Choice P.tr → Energy.BoxFlux P n → RotationsOnLabels ⟨opsOf op, G⟩
  -- 4b. the supercurrent (4a, the vacuum energy: `Energy.FamilyEstimates`)
  fluxFormula : Energy.FluxFormulaHalf D n
  -- 5. short distances
  sectorFreeLimit : ∀ G t, Theories P op n o G t → SectorFreeLimit (withLimit P t)
  shortDistanceFrame : ∀ G t, Theories P op n o G t → RingSplit.ShortDistanceFrame freeM (withLimit P t)
  runningWitness : ∀ G t, Theories P op n o G t → Decay.RunningWitness (withLimit P t)
  expansionBound : ∀ G t, Theories P op n o G t → RingSplit.ExpansionBound (withLimit P t)
  -- 6. charges
  wardBeside : Ordered.WardBesideHalf P o.R n
  stressWard : ∀ G t, Theories P op n o G t → WardLabels.StressWard (withLimit P t)
  currentSpinHalf : ∀ G t, Theories P op n o G t → CurrentSpinHalf (withLimit P t)
  rSquareHalf : ∀ G t, Theories P op n o G t → RSquareHalf (withLimit P t)
  halfMultiplet : ∀ G t, Theories P op n o G t → Action.HalfMultiplet (withLimit P t)
  latticeCharge : ∀ G t, Theories P op n o G t → RingSplit.LatticeCharge (auxOf X t) ⟨opsOf op, G⟩ n
  -- 7. the small torus with 't Hooft flux
  twistedPair : Xi.TwistedPair X
  periodicEstimate : PeriodicEstimate X
  periodicDerivative : ∀ G t, Theories P op n o G t → PeriodicDerivative (auxOf X t) ⟨opsOf op, G⟩
  nullInP : ∀ G t, Theories P op n o G t → Xi.NullInP (auxOf X t)
  sameExpansion : ∀ G t, Theories P op n o G t → Xi.SameExpansion (auxOf X t)


structure JetRegulated (P : Programme) (op : Selection P.R → Moves) (D : Notes P.tr)
    (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop
    extends JetInputs P op D X n o where
  massComparison : Ordered.MassComparisonO o.R o.z (o.notes D)
  contact : Ordered.Contact D o

structure JetZeroMass (P : Programme) (op : Selection P.R → Moves) (D : Notes P.tr)
    (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop
    extends JetInputs P op D X n o where
  contactZero : Ordered.ContactIsLower (tr := massless P.tr) D.G D.R D.z (Ordered.atZero o.R0) o.z0

def JetTrimClaim : Prop :=
  ∀ {P : Programme} {op D X n o}, Energy.Choice P.tr → Grid D → OneMap.Renorm X D →
    ListConditions n → Ordered.Contact D o → Ordered.MassComparisonO o.R o.z (o.notes D) →
    JetInputs P op D X n o → Nonempty (Selection P.R) ∧
      (∃ G t, Theories P op n o G t ∧ AllSectors (withLimit P t)) ∧
      ∀ s : Selection P.R, OnGrid (P.tr.sub s.p s.c s.hp s.hc)

def DataClaim : Prop :=
  ∀ {P : Programme} {op D X n o},
    (JetInputs P op D X n o ↔ SectorInputs P op D X n o) ∧
    (JetRegulated P op D X n o ↔ Regulated P op D X n o) ∧
    (JetZeroMass P op D X n o ↔ ZeroMass P op D X n o)

#print axioms LinearJets.JetInputs
#print axioms LinearJets.JetRegulated
#print axioms LinearJets.JetZeroMass
#print axioms LinearJets.JetTrimClaim
#print axioms LinearJets.DataClaim
end LinearJets
