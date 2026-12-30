import LatticeOpen.Massless
import PhysicalSector.FreeDimensions

/-! Based on LatticeOpen.Leaves. Keep Words and Theories and the
quantifiers on the remaining inputs. The short-distance frame is
required independently of the field equations and the curl identity.
FreeLimitLevel and FieldEquations are both omitted. -/
noncomputable section
open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList LatticeDag.Construct
open LatticeDag.RingSplit.FreeModel (freeM)

open LatticeOpen (Words Theories)
namespace PhysicalSector

structure Reduced (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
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

/-- The open leaves about one programme. Its gluino mass may be positive. -/
structure Residual (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop
    extends Reduced P op D X n o where
  -- 1. size of correlation functions on the large torus
  massComparison : Ordered.MassComparisonO o.R o.z (o.notes D)
  -- 2. from the fields of the notes to ordinary polynomials
  contact : Ordered.Contact D o

/-- The open leaves about one programme with gluino mass 0. `contactZero` is the clause `zero` of `Ordered.Contact`. -/
structure AtZero (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop
    extends Reduced P op D X n o where
  -- 2. from the fields of the notes to ordinary polynomials
  contactZero : Ordered.ContactIsLower (tr := BoundsSplit.massless P.tr) D.G D.R D.z (Ordered.atZero o.R0) o.z0

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
    {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem reduce_common (h : LatticeOpen.CommonLeaves P op D X n o) :
    Reduced P op D X n o where
  filledCells := h.filledCells
  manyFields := h.manyFields
  reflectionPositive := h.reflectionPositive
  derivatives := h.derivatives
  wordRotation := h.wordRotation
  rotationsOnLabels := h.rotationsOnLabels
  fluxFormula := h.fluxFormula
  sectorFreeLimit := h.sectorFreeLimit
  shortDistanceFrame := h.shortDistanceFrame
  runningWitness := h.runningWitness
  expansionBound := h.expansionBound
  wardBeside := h.wardBeside
  stressWard := h.stressWard
  currentSpinHalf := h.currentSpinHalf
  rSquareHalf := h.rSquareHalf
  halfMultiplet := h.halfMultiplet
  latticeCharge := h.latticeCharge
  twistedPair := h.twistedPair
  periodicEstimate := h.periodicEstimate
  periodicDerivative := h.periodicDerivative
  nullInP := h.nullInP
  sameExpansion := h.sameExpansion

theorem reduce_open (h : LatticeOpen.OpenLeaves P op D X n o) :
    Residual P op D X n o :=
  ⟨reduce_common h.toCommonLeaves, h.massComparison, h.contact⟩

theorem reduce_massless (h : LatticeOpen.MasslessLeaves P op D X n o) :
    AtZero P op D X n o :=
  ⟨reduce_common h.toCommonLeaves, h.contactZero⟩

theorem AtZero.residual (h : AtZero P op D X n o) (m : LatticeOpen.Massless P D o) :
    Residual P op D X n o :=
  ⟨h.toReduced, m.massComparison, m.contact h.contactZero⟩

#print axioms PhysicalSector.Reduced
#print axioms PhysicalSector.Residual
#print axioms PhysicalSector.AtZero
#print axioms PhysicalSector.reduce_common
#print axioms PhysicalSector.reduce_open
#print axioms PhysicalSector.reduce_massless
#print axioms PhysicalSector.AtZero.residual
end PhysicalSector
