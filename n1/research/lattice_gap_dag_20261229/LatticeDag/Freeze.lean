import LatticeDag.Root
import LatticeDag.SameLimit
import LatticeDag.Split.Root

/-!
# The list of leaves is complete, and their texts are frozen

Compiling this file is the check. It fails if
* one of the final theorems does not conclude `LatticeGap.Final`;
* a hypothesis of a final theorem is neither data, nor a leaf of the table below, nor one of the listed choices; or a leaf of the table is no such hypothesis;
* the fingerprint of a leaf, of a choice or of a final theorem differs from the table. The final theorems are in the table because a leaf may have premises, which stand
  in the bundles of `Root.lean` and not in the text of the leaf.

A fingerprint is a hash of the elaborated statement together with all definitions below it that are not in Mathlib. Comments, layout and names of bound
variables do not change it, and neither do proofs inside a definition. It detects accidental changes; it is not a cryptographic hash. To change a leaf: write a line on issue #1686, change the text and
replace the number by the one in the error message.
-/

open Lean Elab Command Meta

namespace LatticeDag.Freeze

def library (n : Name) : Bool := [`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible, `ImportGraph, `LeanSearchClient].contains n.getRoot

/-- Is the constant defined outside the library? -/
def own (env : Environment) (c : Name) : Bool := match env.getModuleIdxFor? c with
  | some i => !library env.header.moduleNames[i.toNat]!
  | none => true

def isTheorem (env : Environment) (c : Name) : Bool := match env.find? c with
  | some (.thmInfo _) => true
  | _ => false

/-- The statement, and for a definition also its value. The names of the proofs inside are dropped: Lean numbers them, and they do not change the meaning. -/
def parts (env : Environment) (i : ConstantInfo) : List Expr :=
  let es : List Expr := match i with
    | .defnInfo d => [d.type, d.value]
    | .opaqueInfo d => [d.type, d.value]
    | c => [c.type]
  es.map fun (e : Expr) => e.replace fun (x : Expr) =>
    if x.isConst && own env x.constName! && isTheorem env x.constName! then some (mkConst ``True.intro) else none

partial def below (env : Environment) (c : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains c || !own env c then return seen
  let some i := env.find? c | return seen
  let mut s := seen.insert c
  for e in parts env i do
    for d in e.getUsedConstants do s := below env d s
  match i with
  | .inductInfo d => for k in d.ctors do s := below env k s
  | _ => pure ()
  return s

def fingerprint (env : Environment) (c : Name) : UInt64 := Id.run do
  let names := (below env c {}).toList.toArray.qsort (fun a b => a.toString < b.toString)
  let mut h : UInt64 := 7
  for n in names do
    h := mixHash h (hash n.toString)
    if let some i := env.find? n then for e in parts env i do h := mixHash h (hash e)
  return h

/-- Bundles of hypotheses. They are opened; every field must be a leaf, a choice or a bundle. -/
def bundles : List Name := [``BoundsLeaves, ``ChargeLeaves, ``RingLeaves, ``FieldLeaves, ``XiLeaves, ``VacuaLeaves, ``ClosedPart, ``ProgrammePart, ``FamilyClosed,
  ``Energy.CoreLeaves, ``Energy.FamilyEstimates, ``Ordered.Leaves, ``FieldNodes.ClosedLeaves,
  ``SmallLattice, ``AfterWords, ``SmallPoints, ``SmallLimit, ``SmallClosed, ``Construct.ListConditions]

/-- What a prover may arrange. No leaf. -/
def choices : List Name := [``Energy.Choice, ``FieldNodes.Chosen, ``FieldNodes.Named, ``OneMap.Renorm, ``FieldNodes.AdjointIsReflection, ``Xi.PlusName, ``Energy.OddNames,
  ``Action.NameDims, ``Construct.MirrorList, ``Energy.Lattices, ``Energy.Formulas]

/-- The propositions among the hypotheses of `c`, by the name at the head of the conclusion. -/
def heads (c : Name) : MetaM (Array Name × Name) := do
  forallTelescope (← getConstInfo c).type fun xs t => do
    let mut r := #[]
    for x in xs do
      let ty ← inferType x
      if ← isProp ty then r := r.push (← forallTelescope ty fun _ b => pure b.getAppFn.constName)
    return (r, t.getAppFn.constName)

def fieldHeads (c : Name) : MetaM (Array Name) := do
  let env ← getEnv
  (getStructureFields env c).mapM fun f => do
    let some p := (getStructureInfo env c).getProjFn? ((getStructureFields env c).toList.idxOf f) | throwError "no field {f} in {c}"
    return (← heads p).2

partial def openBundles (c : Name) (seen : NameSet) : MetaM NameSet := do
  if seen.contains c then return seen
  let mut s := seen.insert c
  if bundles.contains c then for f in ← fieldHeads c do s ← openBundles f s
  return s

syntax "check_frozen" (ppLine ident num)* : command

elab_rules : command | `(check_frozen $[$n:ident $k:num]*) => liftTermElabM do
  let tab := (n.map (·.getId)).toList.zip (k.map (·.getNat)).toList
  let env ← getEnv
  let mut bad : Array String := #[]
  let known := tab.map (·.1)
  let mut used : NameSet := {}
  for t in [``LatticeGap.final_of_nodes, ``final_of_leaves, ``final_of_core, ``final_of_small, ``final_of_lattices] do
    let (hs, concl) ← heads t
    if concl != ``LatticeGap.Final then bad := bad.push s!"{t} concludes {concl}"
    unless t == ``LatticeGap.final_of_nodes do for h in hs do used ← openBundles h used
  for b in [``SmallLattice, ``AfterWords] do used ← openBundles b used  -- the same for `final_of_small` and `final_of_lattices`
  used ← openBundles ``ProgrammePart used  -- it occurs inside the hypothesis `rest` of `final_of_core`
  -- order relations on the numbers of `final_of_core`, and its two hypotheses about the choice of the coupling
  let rest : List Name := [``LT.lt, ``Filter.Eventually, ``Exists]
  for u in used do
    unless known.contains u || bundles.contains u || rest.contains u do bad := bad.push s!"hypothesis {u} is not in the table"
  for c in choices do unless known.contains c do bad := bad.push s!"choice {c} is not in the table"
  for (n, k) in tab do
    unless env.contains n do bad := bad.push s!"unknown {n}"; continue
    let h := (fingerprint env n).toNat
    if h != k then bad := bad.push s!"  {n} {h}"
  let unused := known.filter fun n => !used.contains n && !isTheorem env n && n != ``LatticeGap.Final
  -- `Contact` is the stronger statement from which `ContactBounded` follows. `ReflectedIntegral` helps to choose the maps of `Renorm` (`OneMap.null_refl`); it is no hypothesis of the final theorems. `VariationDescends`, `WardBeside` and `OuterDecay` were; they follow from `WardBesideHalf` and `OuterDecayHalf`, as `DilationFlux` from `DilationFluxHalf`. What the final theorems used of `DilationFluxHalf` follows from `ExpansionBound`, `StressWard` and `LinearDilation`. What the final theorems used of `TotalVariationHalf` follows from `TotalFromCharge`. Their texts stay frozen
  unless unused == [``Ordered.Contact, ``OneMap.ReflectedIntegral, ``Decay.DilationFlux, ``NameList.TotalVariationHalf, ``Construct.VariationDescends, ``Ordered.WardBeside, ``Ordered.OuterDecay, ``Decay.DilationFluxHalf] do bad := bad.push s!"in the table, but no hypothesis of a final theorem: {unused}"
  logInfo m!"{tab.length} entries"
  unless bad.isEmpty do throwError "{"\n".intercalate bad.toList}"

end LatticeDag.Freeze

check_frozen
  LatticeDag.BoundsSplit.Grid 2940162502921039998
  LatticeDag.BoundsSplit.GridTranslation 15320865176176704752
  LatticeDag.Charges.ChargeScale 15486431998613540030
  LatticeDag.Charges.LabelAlgebra 1993051287884976649
  LatticeDag.Charges.ChargeSpin 12524824127574424327
  LatticeDag.Charges.ChargeAction 6149019474223601530
  LatticeDag.Charges.ChiralLabels 9040997945614702544
  LatticeDag.Charges.CurrentVariations 4231305542252096661
  LatticeDag.Charges.Reflection 3597821960859172808
  LatticeDag.Charges.PowerDecay 16740151969584160589
  LatticeDag.Charges.LogLower 8324063297353552352
  LatticeDag.FieldNodes.Chessboard 9575258665836919688
  LatticeDag.Energy.FluxAtRealTime 7607513980612503815
  LatticeDag.Energy.PartitionSize 14294024588337071260
  LatticeDag.Energy.OnePoint 12346382530004494863
  LatticeDag.Energy.TwistBound 2964500625434988801
  LatticeDag.Energy.SmallBoxes 16517096185422515337
  LatticeDag.Energy.CouplingRate 2642869686898521070
  LatticeDag.Energy.TwoBoxes 5139596463806516428
  LatticeDag.Energy.EnergyGrowth 1731776828776998193
  LatticeDag.Energy.EnergyNonneg 4101240381508230850
  LatticeDag.Energy.FluxNonneg 1886265727336498259
  LatticeDag.Energy.AnalyticMoment 16680037097786797309
  LatticeDag.Energy.FamilyAnalysis 4896091141760521064
  LatticeDag.Energy.FluxFormula 4811585195903178642
  LatticeDag.Energy.ConservedBeside 15260791568915977693
  LatticeDag.FieldNodes.PointFunctions 4002329992096427239
  LatticeDag.FieldNodes.Translations 659146168550207223
  LatticeDag.FieldNodes.Rotations 151567034450737499
  LatticeDag.FieldNodes.Derivatives 11460683136282356373
  LatticeDag.FieldNodes.ReflectionPositivity 4200417680493275152
  LatticeDag.FieldNodes.FieldEquations 299108519314746311
  LatticeDag.FieldNodes.WordSpace 10463684227000439255
  LatticeDag.FieldNodes.PoincareAction 8948717042244718759
  LatticeDag.FieldNodes.RealTimeFields 15155430239411272525
  LatticeDag.FieldNodes.CovariantCyclic 5488755762090741179
  LatticeDag.FieldNodes.TubeContinuation 8276486191037715815
  LatticeDag.FieldNodes.Swap 5967532591770300656
  LatticeDag.FieldNodes.SectorFreeLimit 10947797295550381120
  LatticeDag.FieldNodes.FreeLimitLevel 13147882446883818850
  LatticeDag.Ordered.FilledCellsO 10256041929160973157
  LatticeDag.Ordered.ReflectionPositiveO 12088541846222905776
  LatticeDag.Ordered.MassComparisonO 8339700413070887487
  LatticeDag.Ordered.ManyFieldsO 18273513157943426347
  LatticeDag.Ordered.SeparatedWordsO 10419132343902643687
  LatticeDag.Ordered.EuclideanWardO 7762130597258901860
  LatticeDag.Ordered.Contact 17029868964310444838
  LatticeDag.Ordered.ContactBounded 16959111764057155660
  LatticeDag.Ring.SpinTable 17809190789791493855
  LatticeDag.Ring.SquareNotClosed 13719445903700722329
  LatticeDag.Ring.InfinitesimalExact 18318313351131384157
  LatticeDag.Ring.EuclideanExpansion 11652542602341663133
  LatticeDag.Ring.NeutralExact 7204502132405686416
  LatticeDag.Ring.AverageClosed 8534025450373548877
  LatticeDag.OneMap.ReflectedIntegral 10908316975468602548
  LatticeDag.BoundsSplit.SeamTranslation 10136085327929589577
  LatticeDag.Sectors.JointSmearing 11835976474370920357
  LatticeDag.Sectors.ProductsDense 1919075954452785094
  LatticeDag.Sectors.TubeFunction 3152115853081779005
  LatticeDag.Sectors.Localization 9678024690614063245
  LatticeDag.Sectors.ProductsConverge 14454133527415730737
  LatticeDag.Sectors.FieldAtPoint 6607025199889996422
  LatticeDag.Sectors.LimitFormBounded 10741750263832461965
  LatticeDag.Sectors.LorentzFixed 7723941104726570036
  LatticeDag.Sectors.CentralMeasure 9501927697076231061
  LatticeDag.Sectors.SectorFibres 14687996465896696726
  LatticeDag.Sectors.SectorCharges 6545024758646275811
  LatticeDag.Sectors.SectorVacuum 8306224824888483259
  LatticeDag.ChargeWitness.WardAtRealTime 8113475842936545452
  LatticeDag.Xi.TwistedPair 12020468492069665563
  LatticeDag.Xi.PeriodicBound 8156507825426136679
  LatticeDag.Xi.PeriodicLimits 3438311896992353848
  LatticeDag.Xi.PeriodicLocal 17122024173165154763
  LatticeDag.Xi.NullInP 14001279876322940165
  LatticeDag.Xi.SameExpansion 11443027344413841149
  LatticeDag.Xi.ConstantPair 17706655966344481441
  LatticeDag.Xi.LocalWard 16472939665526627138
  LatticeDag.Xi.TorusSum 4587116963039878551
  LatticeDag.Xi.ShellLimit 10051163734263560783
  LatticeDag.Energy.Choice 14120230291830326821
  LatticeDag.FieldNodes.Chosen 543580353655892821
  LatticeDag.FieldNodes.Named 6747049241141133341
  LatticeDag.OneMap.Renorm 16643962065739940288
  LatticeDag.FieldNodes.AdjointIsReflection 673141046993101984
  LatticeDag.Xi.PlusName 10207720650964493392
  LatticeDag.Energy.OddNames 9394162647370408249
  LatticeGap.Final 14211787169190504812
  LatticeGap.final_of_nodes 16918613510013641647
  LatticeDag.final_of_leaves 18394873001156680276
  LatticeDag.final_of_core 17394318381751998123
  LatticeDag.Action.HalfMultiplet 10921935643762135170
  LatticeDag.Decay.DilationFlux 11444727623246782810
  LatticeDag.Decay.SmallCluster 6291194249228393066
  LatticeDag.Decay.RunningWitness 7472500707414170424
  LatticeDag.Decay.ChargesAct 566793081630495349
  LatticeDag.NameList.TotalVariationHalf 2230727842581162744
  LatticeDag.Action.ChargesFromLabels 16541587398496483216
  LatticeDag.Action.TotalFromCharge 14869783043359807906
  LatticeDag.Flow.LinearDilation 8271820815164320321
  LatticeDag.WardLabels.StressWard 8667529388913281339
  LatticeDag.NameList.CurrentSpinHalf 8288802848827476331
  LatticeDag.NameList.RSquareHalf 16181240822982143699
  LatticeDag.Split.LatticeTranslation 512468741472339750
  LatticeDag.Split.RotationsOnLabels 1757925423286213660
  LatticeDag.Split.PeriodicDerivative 14942790740067169327
  LatticeDag.Split.WordRotationO 15097008973821046180
  LatticeDag.Split.OrderedKernel 12040656820983103327
  LatticeDag.Split.PeriodicEstimate 9123383709374033842
  LatticeDag.Split.TorusTranslation 5115701183054535489
  LatticeDag.RingSplit.ExpansionBound 3808033010170095384
  LatticeDag.RingSplit.RegularKernel 9206752186840174687
  LatticeDag.RingSplit.ShortDistanceFrame 4121256613783197348
  LatticeDag.RingSplit.FreeFacts 2889650488002152031
  LatticeDag.RingSplit.LatticeCharge 16271743381084048871
  LatticeDag.RingSplit.ScalarStep 5610176363545377969
  LatticeDag.Action.NameDims 15104677840944310963
  LatticeDag.Construct.VariationDescends 4882038211158087615
  LatticeDag.Ordered.WardBeside 1493689427428231579
  LatticeDag.Ordered.OuterDecay 15093239777725610476
  LatticeDag.Ordered.WardBesideHalf 10598855081761047874
  LatticeDag.Ordered.OuterDecayHalf 15339980980478645198
  LatticeDag.Energy.FluxFormulaHalf 2840008884353849024
  LatticeDag.Decay.DilationFluxHalf 18181885533202857566
  LatticeDag.Construct.MirrorList 4841184861627772196
  LatticeDag.final_of_small 2170101569875791408
  LatticeDag.Energy.CouplingShift 15085169622307932650
  LatticeDag.Energy.Lattices 10475094948605131821
  LatticeDag.Energy.PartitionHolomorphic 7327592716643590301
  LatticeDag.Energy.PartitionBound 9033089540372833087
  LatticeDag.Energy.Formulas 5643804498498370556
  LatticeDag.final_of_lattices 10316256806056937503
