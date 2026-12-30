import SfrClaim

/-!
# Native inputs after obtaining the null bound from sectors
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

open LatticeDag.Construct

/-- The fields of LatticeOpen.CommonLeaves after the sector rank argument.
The dimension inequality also admits a purely free-field sufficient test. -/
structure SectorInputs (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  -- 1. size of correlation functions on the large torus
  filledCells : Ordered.FilledCellsO (o.notes D)
  manyFields : Ordered.ManyFieldsO (o.notes D)
  reflectionPositive : Ordered.ReflectionPositiveO (o.notes D)
  -- 3. the fields: derivatives, field equations, rotations
  derivatives : ∀ G, Words P op o G → FieldNodes.Derivatives P ⟨opsOf op, G⟩
  fieldEquations : (∀ G, Words P op o G → FieldNodes.FieldEquations P ⟨opsOf op, G⟩) ∨ FreeReadings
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


def AllSectors (P : Programme) : Prop :=
  P.VacuumEnergyZero ∧ P.NullFields ∧ P.FieldsInSectors ∧
    ∀ s, Nonempty (Central (P.limit s).T) ∧
      ∀ C : Central (P.limit s).T, ReportTests C ∧ StrongLimit s (P.limit s) C

def TrimClaim : Prop :=
  ∀ {P : Programme} {op D X n o}, Energy.Choice P.tr → Grid D → OneMap.Renorm X D →
    ListConditions n → Ordered.Contact D o → Ordered.MassComparisonO o.R o.z (o.notes D) →
    SectorInputs P op D X n o → Nonempty (Selection P.R) ∧
      (∃ G t, Theories P op n o G t ∧ AllSectors (withLimit P t)) ∧
      ∀ s : Selection P.R, OnGrid (P.tr.sub s.p s.c s.hp s.hc)

#print axioms SourcedLimits.SectorInputs
#print axioms SourcedLimits.AllSectors
#print axioms SourcedLimits.TrimClaim
end SourcedLimits
