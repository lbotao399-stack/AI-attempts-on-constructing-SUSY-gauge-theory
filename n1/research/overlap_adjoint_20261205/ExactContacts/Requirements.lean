import ExactContacts.Currents
import ExactContacts.TraceMargin

/-!
# The estimates with no choice of charges as input

Only the local shell tests are required for the two supercharge
actions. Every estimate involving the limit is evaluated with
the pair obtained from those tests.
-/

noncomputable section
open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open NativeWindow LatticeDag.FieldNodes LatticeDag.Construct LatticeDag.Split LatticeOpen
open LatticeDag.NameList LatticeGap.Xi
namespace ExactContacts
open LatticeDag.Compact GoT.Theory LatticeDag.ChargeWitness MagneticVacuum
open IndexRoot NativeStages

open FieldBasis

structure Requirements (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (j : Currents)
    (o : Ordered.Fields P) (a : Jet.Regular o.R) : Prop where
  wardBeside : testsHalf Jet.old o.R j.base
  manyFields : Ordered.ManyFieldsO (o.notes D)
  reflectionPositive : ∀ d, ∀ᶠ i in atTop, PositiveAt (o.notes D) d i
  wordRotation : Energy.Choice P.tr → Energy.BoxFlux P j.base → WordRotationO P o.R (opsOf op)
  latticeRotations : ∀ G, Words P op o G → Energy.Choice P.tr → Energy.BoxFlux P j.base → Recon.Quarter.QuarterCovariant P.R → Recon.Quarter.LatticeRotations ⟨opsOf op, G⟩
  fluxFormula : Energy.FluxFormulaHalf D j.base
  sectorFreeLimit : ∀ G t, Theories P op (j.namedFields a wardBeside) o G t → SectorFreeLimit (withLimit P t)
  stagedFrame : ∀ G t, Theories P op (j.namedFields a wardBeside) o G t → FrameRotations.Staged (withLimit P t)
  charged : ∀ G t, Theories P op (j.namedFields a wardBeside) o G t → ChargedWave.Pair (withLimit P t) j.base
  expansionBound : ∀ G t, Theories P op (j.namedFields a wardBeside) o G t → RingSplit.ExpansionBound (withLimit P t)
  stressWard : ∀ G t, Theories P op (j.namedFields a wardBeside) o G t → WardLabels.StressWard (withLimit P t)
  measuredLaw : ∀ G t, Theories P op (j.namedFields a wardBeside) o G t →
    LatticeFacts (withLimit P t) ⟨opsOf op,G⟩ → ∀ b : Selection P.R, EnergyZero (t b).T →
      ChiralAlignment.MeasuredAt (P:=withLimit P t) j.base b
  signal : Marked.SpreadMargin X
  periodicEstimate : Jet.admits X Jet.bounded
  nullOnP : ∀ G t, Theories P op (j.namedFields a wardBeside) o G t → Jet.Comparison (auxOf X t)
  sameExpansion : ∀ G t, Theories P op (j.namedFields a wardBeside) o G t → Xi.SameExpansion (auxOf X t)


namespace Requirements
variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {j : Currents} {o : Ordered.Fields P} {a : Jet.Regular o.R}

theorem prices (h : Requirements P op D X j o a) :
    Prices P op D X (j.namedFields a h.wardBeside) o :=
  { h with
    signal := (Marked.tail_iff_spread X).mpr h.signal
    wardBeside := (j.laws a h.wardBeside).2.1
    measuredLaw := fun G t w f =>
      (ChiralAlignment.clover (j.original a h.wardBeside).2 f w.chosen w.named
        (h.measuredLaw G t w f)).2 }

theorem exact_tests : Requirements P op D X j o a ↔
    ∃ u : testsHalf Jet.old o.R j.base, Prices P op D X (j.namedFields a u) o := by
  refine ⟨fun h => ⟨h.wardBeside,h.prices⟩,?_⟩
  rintro ⟨u,h⟩
  exact { h with signal := (Marked.tail_iff_spread X).mp h.signal, wardBeside := u, measuredLaw := fun G t w f b z =>
    (h.measuredLaw G t w f b z).2 }

end Requirements

end ExactContacts
