import ExactContacts.Tests
import NativeStages.Conditions

/-!
# Programme estimates after the choice of representatives

The following fields are copied from NativeStages.StageData.
Their types are compared in the audit. All refer to the displayed
programme, with no inference from estimates for a different map.
-/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
open NativeWindow LatticeDag.FieldNodes LatticeDag.Construct LatticeDag.Split LatticeOpen
open LatticeDag.NameList LatticeGap.Xi
namespace ExactContacts

open LatticeDag.Compact GoT.Theory LatticeDag.ChargeWitness MagneticVacuum
open IndexRoot NativeStages

structure Estimates (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  manyFields : Ordered.ManyFieldsO (o.notes D)
  reflectionPositive : ∀ d, ∀ᶠ i in atTop, PositiveAt (o.notes D) d i
  derivatives : ∀ G, Words P op o G → FieldNodes.Derivatives P ⟨opsOf op, G⟩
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
  signal : Signal X
  periodicEstimate : PeriodicTests.Pointwise X
  nullOnP : ∀ G t, Theories P op n o G t → Recon.NullOnP (auxOf X t)
  sameExpansion : ∀ G t, Theories P op n o G t → Xi.SameExpansion (auxOf X t)

namespace Seed
variable {tr : Trajectory} (s : Seed tr)
  (l : Selection (ordinary s.ordered) → Mixture) (p : Profiles s.small) (r : ℕ)
  {op : Selection (s.programme l).R → Moves} {names : Names}

theorem stage_data
    (a : Estimates (s.programme l) op (s.notes r) (s.auxiliary l p) names (s.fields l r)) :
    StageData (s.programme l) op (s.notes r) (s.auxiliary l p) names (s.fields l r) :=
  { a with turn := s.exterior l r }

theorem stage_zero
    (a : Estimates (s.programme l) op (s.notes r) (s.auxiliary l p) names (s.fields l r)) :
    StageZero (s.programme l) op (s.notes r) (s.auxiliary l p) names (s.fields l r) :=
  ⟨s.stage_data l p r a,fun _ _ _ => 0,fun d =>
    Eventually.of_forall fun i => (s.tests l r d i).2⟩

theorem stage_open
    (a : Estimates (s.programme l) op (s.notes r) (s.auxiliary l p) names (s.fields l r))
    (b : Ordered.MassComparisonO (s.fields l r).R (s.fields l r).z ((s.fields l r).notes (s.notes r))) :
    StageOpen (s.programme l) op (s.notes r) (s.auxiliary l p) names (s.fields l r) :=
  ⟨s.stage_data l p r a,b,fun _ _ _ => 0,fun _ _ _ => 0,fun d =>
    Eventually.of_forall (s.tests l r d)⟩

end Seed
end ExactContacts
