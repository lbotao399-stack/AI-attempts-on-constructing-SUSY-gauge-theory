import ExactContacts.Roots
import ExactContacts.JetSeed
import ExactContacts.JetComparison
import ExactContacts.JetBounds
import ExactContacts.Pair

/-!
# Sixteen estimates for the derivative-compatible family

The periodic bound needs only independent label columns. The
comparison is stated as a matrix problem at every finite level.
The signal is a margin on the unnormalized two-mark integral.
All hypotheses are on the final, common programme.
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

structure Prices (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  manyFields : Ordered.ManyFieldsO (o.notes D)
  reflectionPositive : ∀ d, ∀ᶠ i in atTop, PositiveAt (o.notes D) d i
  wordRotation : Energy.Choice P.tr → Energy.BoxFlux P n → WordRotationO P o.R (opsOf op)
  latticeRotations : ∀ G, Words P op o G → Energy.Choice P.tr → Energy.BoxFlux P n → Recon.Quarter.QuarterCovariant P.R → Recon.Quarter.LatticeRotations ⟨opsOf op, G⟩
  fluxFormula : Energy.FluxFormulaHalf D n
  sectorFreeLimit : ∀ G t, Theories P op n o G t → SectorFreeLimit (withLimit P t)
  stagedFrame : ∀ G t, Theories P op n o G t → FrameRotations.Staged (withLimit P t)
  charged : ∀ G t, Theories P op n o G t → ChargedWave.Pair (withLimit P t) n
  expansionBound : ∀ G t, Theories P op n o G t → RingSplit.ExpansionBound (withLimit P t)
  wardBeside : Ordered.WardBesideHalf P o.R n
  stressWard : ∀ G t, Theories P op n o G t → WardLabels.StressWard (withLimit P t)
  measuredLaw : ∀ G t, Theories P op n o G t →
    LatticeFacts (withLimit P t) ⟨opsOf op,G⟩ → ChiralAlignment.Input (withLimit P t) n
  signal : Marked.TailMargin X
  periodicEstimate : Jet.admits X Jet.bounded
  nullOnP : ∀ G t, Theories P op n o G t → Jet.Comparison (auxOf X t)
  sameExpansion : ∀ G t, Theories P op n o G t → Xi.SameExpansion (auxOf X t)


namespace Seed
variable {tr : Trajectory} (s : Seed tr)
  (l : Selection (ordinary s.derived.ordered) → Mixture)
  (o : Selection (s.derived.programme l).R → Moves)
  (p : Profiles s.small) (r : ℕ) {names : Names}

theorem estimates
    (a : Prices (s.derived.programme l) (Jet.physical (s.derived.programme l) o)
      (s.derived.notes r) (s.derived.auxiliary l p) names (s.derived.fields l r)) :
    Estimates (s.derived.programme l) (Jet.physical (s.derived.programme l) o)
      (s.derived.notes r) (s.derived.auxiliary l p) names (s.derived.fields l r) :=
  { a with
    derivatives := s.derivatives l o r
    signal := (Marked.signal_iff_tail _).mpr a.signal
    periodicEstimate := (Jet.bounded_iff (X:=s.derived.auxiliary l p) s.both_regular.2).mpr a.periodicEstimate
    nullOnP := fun G t h => (Jet.null_iff (auxOf (s.derived.auxiliary l p) t) s.both_regular.2).mpr
      (Jet.transfer_of_matrices (a.nullOnP G t h)) }

theorem exact_prices (z : tr.Massless) :
    Prices (s.derived.programme l) (Jet.physical (s.derived.programme l) o)
      (s.derived.notes r) (s.derived.auxiliary l p) names (s.derived.fields l r) ↔
    Estimates (s.derived.programme l) (Jet.physical (s.derived.programme l) o)
      (s.derived.notes r) (s.derived.auxiliary l p) names (s.derived.fields l r) := by
  refine ⟨s.estimates l o p r,fun a => ?_⟩
  exact { a with
    signal := (Marked.signal_iff_tail _).mp a.signal
    periodicEstimate := (Jet.bounded_iff (X:=s.derived.auxiliary l p) s.both_regular.2).mp a.periodicEstimate
    nullOnP := fun G t h => (Jet.massless_iff (X:=auxOf (s.derived.auxiliary l p) t) s.both_regular.2 z).mp (a.nullOnP G t h) }

end Seed

end ExactContacts
