import NativeStages.Reindex

/-! Use the exact fields of IndexRoot.Inputs, with a separate period threshold per weight bound only in reflection and contact. There is no change to the number of physical tests. -/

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
open IndexRoot

structure StageData (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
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
  turn : NullTwist.exteriorTest o.R0 D.G
  signal : Signal X
  periodicEstimate : PeriodicTests.Pointwise X
  nullOnP : ∀ G t, Theories P op n o G t → Recon.NullOnP (auxOf X t)
  sameExpansion : ∀ G t, Theories P op n o G t → Xi.SameExpansion (auxOf X t)

structure StageOpen (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop
    extends StageData P op D X n o where
  massComparison : Ordered.MassComparisonO o.R o.z (o.notes D)
  contact : ∃ r s, ∀ d, ∀ᶠ i in atTop, massiveAt D o r d i ∧ zeroAt D o s d i

structure StageZero (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop
    extends StageData P op D X n o where
  contactZero : ∃ s, ∀ d, ∀ᶠ i in atTop, zeroAt D o s d i

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}
variable {op : Selection P.R → Moves} {names : Names}

theorem StageOpen.ready (h : StageOpen P op B X names o) :
    BoundedTests B o := by
  obtain ⟨r,s,t⟩ := h.contact
  exact ⟨r,s,fun d => ((t d).and (h.reflectionPositive d)).mono
    fun _ e => ⟨e.1.1,e.1.2,e.2⟩⟩

theorem StageZero.ready (h : StageZero P op B X names o) :
    ZeroTests B o := by
  obtain ⟨s,t⟩ := h.contactZero
  exact ⟨s,fun d => (t d).and (h.reflectionPositive d)⟩

end NativeStages

#print axioms NativeStages.StageOpen.ready
#print axioms NativeStages.StageZero.ready
