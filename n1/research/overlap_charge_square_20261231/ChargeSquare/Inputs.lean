import LatticeOpen.Leaves

/-! The fields of LatticeOpen.Leaves without rSquareHalf. All the other projection types are unchanged. -/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag

namespace ChargeSquare

open LatticeGap.Xi LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

structure Remaining (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  filledCells : Ordered.FilledCellsO (o.notes D)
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
  contact : Ordered.Contact D o


structure ZeroRest (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop
    extends Remaining P op D X n o where
  contactZero : Ordered.ContactIsLower (tr := massless P.tr) D.G D.R D.z (Ordered.atZero o.R0) o.z0

end ChargeSquare
