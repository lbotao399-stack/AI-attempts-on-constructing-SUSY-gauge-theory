import LatticeDag.Split.Root

/-!
# The open leaves

Every leaf without a proof is one field here, and nothing else is. The groups are those of `CORE.md` in the DAG package. If a leaf is proved: remove its field, and put its theorem into `Final.lean`.
The eight leaves about the family of couplings (group 4a) are the fields of `LatticeDag.Energy.FamilyEstimates`; the other ones are the fields of `OpenLeaves`.
`CommonLeaves` are those that both root theorems use. `OpenLeaves` adds two for a programme with any allowed gluino mass, `MasslessLeaves` adds one for gluino mass 0.
-/

open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList LatticeDag.Construct
open LatticeDag.RingSplit.FreeModel (freeM)

namespace LatticeOpen

/-- `G` are the functions of the words in the limit. They exist (`LatticeDag.functions`). -/
structure Words (P : Programme) (op : Selection P.R → Moves) (o : Ordered.Fields P) (G : Selection P.R → Points) : Prop where
  words : Ordered.SeparatedWordsO P o.R ⟨opsOf op, G⟩
  smooth : SmoothPoints (P := P) ⟨opsOf op, G⟩

/-- `t` are the limit theories with the functions `G`. They exist (`LatticeDag.limits`). -/
structure Theories (P : Programme) (op : Selection P.R → Moves) (n : Names) (o : Ordered.Fields P) (G : Selection P.R → Points) (t : Selection P.R → Mixture) : Prop
    extends Words P op o G where
  chosen : Chosen (withLimit P t) ⟨opsOf op, G⟩
  named : Named (withLimit P t) n
  supplied : Action.Supplied (withLimit P t)

/-- The open leaves about one programme, without `MassComparisonO` and `Contact`. A leaf on the functions `G` is asked for all `Words`, a leaf on the limit theories for all `Theories`. -/
structure CommonLeaves (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop where
  -- 1. size of correlation functions on the large torus
  filledCells : Ordered.FilledCellsO (o.notes D)
  manyFields : Ordered.ManyFieldsO (o.notes D)
  reflectionPositive : Ordered.ReflectionPositiveO (o.notes D)
  -- 3. the fields: derivatives, field equations, rotations
  derivatives : ∀ G, Words P op o G → FieldNodes.Derivatives P ⟨opsOf op, G⟩
  fieldEquations : ∀ G, Words P op o G → FieldNodes.FieldEquations P ⟨opsOf op, G⟩
  wordRotation : Energy.Choice P.tr → Energy.BoxFlux P n → WordRotationO P o.R (opsOf op)
  rotationsOnLabels : ∀ G, Words P op o G → Energy.Choice P.tr → Energy.BoxFlux P n → RotationsOnLabels ⟨opsOf op, G⟩
  -- 4b. the supercurrent (4a, the vacuum energy: `Energy.FamilyEstimates`)
  fluxFormula : Energy.FluxFormulaHalf D n
  -- 5. short distances
  freeLimitLevel : ∀ G, Words P op o G → FieldNodes.FreeLimitLevel P ⟨opsOf op, G⟩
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
  squareNotClosed : ∀ G t, Theories P op n o G t → Ring.SquareNotClosed (withLimit P t)
  latticeCharge : ∀ G t, Theories P op n o G t → RingSplit.LatticeCharge (auxOf X t) ⟨opsOf op, G⟩ n
  -- 7. the small torus with 't Hooft flux
  twistedPair : Xi.TwistedPair X
  periodicEstimate : PeriodicEstimate X
  periodicDerivative : ∀ G t, Theories P op n o G t → PeriodicDerivative (auxOf X t) ⟨opsOf op, G⟩
  nullInP : ∀ G t, Theories P op n o G t → Xi.NullInP (auxOf X t)
  sameExpansion : ∀ G t, Theories P op n o G t → Xi.SameExpansion (auxOf X t)

/-- The open leaves about one programme. Its gluino mass may be positive. -/
structure OpenLeaves (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop
    extends CommonLeaves P op D X n o where
  -- 1. size of correlation functions on the large torus
  massComparison : Ordered.MassComparisonO o.R o.z (o.notes D)
  -- 2. from the fields of the notes to ordinary polynomials
  contact : Ordered.Contact D o

/-- The open leaves about one programme with gluino mass 0. `contactZero` is the clause `zero` of `Ordered.Contact`. -/
structure MasslessLeaves (P : Programme) (op : Selection P.R → Moves) (D : BoundsSplit.Notes P.tr) (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P) : Prop
    extends CommonLeaves P op D X n o where
  -- 2. from the fields of the notes to ordinary polynomials
  contactZero : Ordered.ContactIsLower (tr := massless P.tr) D.G D.R D.z (Ordered.atZero o.R0) o.z0

end LatticeOpen
