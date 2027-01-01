import NativeStages.Conditions

/-! A single estimate on the input fields, separate from every other assumption and all transport. The first record has no positivity, contact or mass comparison field. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
open NativeWindow LatticeDag.FieldNodes LatticeDag.Construct LatticeDag.Split LatticeOpen
open LatticeDag.NameList LatticeGap.Xi
namespace NativeStages

open LatticeDag.Compact GoT.Theory LatticeDag.ChargeWitness MagneticVacuum

structure OtherData (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  manyFields : Ordered.ManyFieldsO (o.notes D)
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
  turn : NullTwist.exteriorTest o.R0 D.G
  signal : Signal X
  periodicEstimate : PeriodicTests.Pointwise X
  nullOnP : ∀ G t, Theories P op n o G t → Recon.NullOnP (auxOf X t)
  sameExpansion : ∀ G t, Theories P op n o G t → Xi.SameExpansion (auxOf X t)

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}
variable {op : Selection P.R → Moves} {names : Names}

theorem other (h : StageData P op B X names o) : OtherData P op B X names o := { h with }

theorem zero_inputs :
    StageZero P op B X names o ↔ OtherData P op B X names o ∧ ZeroTests B o := by
  constructor
  · exact fun h => ⟨other h.toStageData,h.ready⟩
  rintro ⟨a,s,t⟩
  exact ⟨{ a with reflectionPositive := fun d => (t d).mono fun _ e => e.2 },
    s,fun d => (t d).mono fun _ e => e.1⟩

theorem open_inputs :
    StageOpen P op B X names o ↔ OtherData P op B X names o ∧
      Ordered.MassComparisonO o.R o.z (o.notes B) ∧ BoundedTests B o := by
  constructor
  · exact fun h => ⟨other h.toStageData,h.massComparison,h.ready⟩
  rintro ⟨a,c,r,s,t⟩
  exact ⟨{ a with reflectionPositive := fun d => (t d).mono fun _ e => e.2.2 },c,
    r,s,fun d => (t d).mono fun _ e => ⟨e.1,e.2.1⟩⟩

end NativeStages

#print axioms NativeStages.other
#print axioms NativeStages.zero_inputs
#print axioms NativeStages.open_inputs
