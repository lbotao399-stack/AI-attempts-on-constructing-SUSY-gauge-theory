import ChargedWave.Direction
import ChiralAlignment.Forward
import MagneticVacuum.Inputs

/-! Adapted from AxialCurrent.Inputs at the pinned commit. Use measured A fluxes and the dotted law at the actual fixed names on every selected programme. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace ChiralAlignment

open MagneticVacuum

open LatticeDag.BoundsSplit LatticeDag.Compact GoT.Theory LatticeDag.FieldNodes LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)
open FixedWords

structure CalibratedData (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  manyFields : Ordered.ManyFieldsO (o.notes D)
  reflectionPositive : Ordered.ReflectionPositiveO (o.notes D)
  derivatives : ∀ G, Words P op o G → FieldNodes.Derivatives P ⟨opsOf op, G⟩
  wordRotation : Energy.Choice P.tr → Energy.BoxFlux P n → WordRotationO P o.R (opsOf op)
  latticeRotations : ∀ G, Words P op o G → Energy.Choice P.tr → Energy.BoxFlux P n → Recon.Quarter.QuarterCovariant P.R → Recon.Quarter.LatticeRotations ⟨opsOf op, G⟩
  fluxFormula : Energy.FluxFormulaHalf D n
  sectorFreeLimit : ∀ G t, Theories P op n o G t → SectorFreeLimit (withLimit P t)
  shortDistanceFrame : ∀ G t, Theories P op n o G t → RingSplit.ShortDistanceFrame freeM (withLimit P t)
  charged : ∀ G t, Theories P op n o G t → ChargedWave.Pair (withLimit P t) n
  expansionBound : ∀ G t, Theories P op n o G t → RingSplit.ExpansionBound (withLimit P t)
  wardBeside : Ordered.WardBesideHalf P o.R n
  stressWard : ∀ G t, Theories P op n o G t → WardLabels.StressWard (withLimit P t)
  measuredLaw : ∀ G t, Theories P op n o G t →
    LatticeFacts (withLimit P t) ⟨opsOf op,G⟩ → Input (withLimit P t) n
  latticeCharge : ∀ G t, Theories P op n o G t → RingSplit.LatticeCharge (auxOf X t) ⟨opsOf op, G⟩ n
  signal : Signal X
  periodicEstimate : PeriodicTests.Pointwise X
  nullOnP : ∀ G t, Theories P op n o G t → Recon.NullOnP (auxOf X t)
  sameExpansion : ∀ G t, Theories P op n o G t → Xi.SameExpansion (auxOf X t)

structure CalibratedOpen (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop
    extends CalibratedData P op D X n o where
  massComparison : Ordered.MassComparisonO o.R o.z (o.notes D)
  contact : FixedWords.ContactN D o

structure CalibratedZero (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop
    extends CalibratedData P op D X n o where
  contactZero : Ordered.ContactIsLowerN (tr := massless P.tr) D.G D.R D.z (Ordered.atZero o.R0) o.z0

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

theorem CalibratedZero.on_zero (h : CalibratedZero P op D X n o) (m : Massless P D o) : CalibratedOpen P op D X n o :=
  { h.toCalibratedData with massComparison := m.massComparison, contact := FixedWords.contact_N m h.contactZero }

end ChiralAlignment

#print axioms ChiralAlignment.CalibratedZero.on_zero
