import LatticeOpen.Massless

/-! The #2414 programme with no filled-cell estimate. Both contacts allow the derivative order to depend on word length. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open GoT.Theory LatticeGap.Xi LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

structure ContactN {P : Programme} (D : Notes P.tr) (o : Ordered.Fields P) : Prop where
  massive : Ordered.ContactIsLowerN D.G P.R (tiedScalar P.R D) o.R o.z
  zero : Ordered.ContactIsLowerN (tr := massless P.tr) D.G D.R D.z (Ordered.atZero o.R0) o.z0

structure Remaining (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  manyFields : Ordered.ManyFieldsO (o.notes D)
  reflectionPositive : Ordered.ReflectionPositiveO (o.notes D)
  derivatives : ∀ G, Words P op o G → FieldNodes.Derivatives P ⟨opsOf op, G⟩
  wordRotation : Energy.Choice P.tr → Energy.BoxFlux P n → WordRotationO P o.R (opsOf op)
  latticeRotations : ∀ G, Words P op o G → Energy.Choice P.tr → Energy.BoxFlux P n → Recon.Quarter.QuarterCovariant P.R → Recon.Quarter.LatticeRotations ⟨opsOf op, G⟩
  fluxFormula : Energy.FluxFormulaHalf D n
  sectorFreeLimit : ∀ G t, Theories P op n o G t → SectorFreeLimit (withLimit P t)
  shortDistanceFrame : ∀ G t, Theories P op n o G t → RingSplit.ShortDistanceFrame freeM (withLimit P t)
  runningWitness : ∀ G t, Theories P op n o G t → Decay.RunningWitness (withLimit P t)
  expansionBound : ∀ G t, Theories P op n o G t → RingSplit.ExpansionBound (withLimit P t)
  wardBeside : Ordered.WardBesideHalf P o.R n
  stressWard : ∀ G t, Theories P op n o G t → WardLabels.StressWard (withLimit P t)
  halfMultiplet : ∀ G t, Theories P op n o G t → Action.HalfMultiplet (withLimit P t)
  latticeCharge : ∀ G t, Theories P op n o G t → RingSplit.LatticeCharge (auxOf X t) ⟨opsOf op, G⟩ n
  twistedPair : Xi.TwistedPair X
  periodicEstimate : PeriodicEstimate X
  nullOnP : ∀ G t, Theories P op n o G t → Recon.NullOnP (auxOf X t)
  sameExpansion : ∀ G t, Theories P op n o G t → Xi.SameExpansion (auxOf X t)


structure OpenRest (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop
    extends Remaining P op D X n o where
  massComparison : Ordered.MassComparisonO o.R o.z (o.notes D)
  contact : ContactN D o


structure ZeroRest (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop
    extends Remaining P op D X n o where
  contactZero : Ordered.ContactIsLowerN (tr := massless P.tr) D.G D.R D.z (Ordered.atZero o.R0) o.z0

end FixedWords
