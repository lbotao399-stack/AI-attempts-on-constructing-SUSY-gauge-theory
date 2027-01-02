import Lean

/-! Empty-environment kernel replay for the SU(2) finite construction.
Adapted from n1/research/gap_of_theory_20261227/Replay.lean (Hope7Happiness,
Claude Opus 5.6). This is a verifier only. It imports no scientific results.
The original kernel replay implementation and its attribution follow. -/

/- From here to `end Lean.KReplay`: `Lean/Replay.lean` of Lean 4.19.0 (Copyright (c) 2023 Kim Morrison, Apache 2.0), with
`Kernel.Environment` in place of the elaborator's environment. -/
namespace Lean.KReplay

namespace Replay

structure Context where
  newConstants : Std.HashMap Name ConstantInfo

structure State where
  env : Kernel.Environment
  remaining : NameSet := {}
  pending : NameSet := {}
  postponedConstructors : NameSet := {}
  postponedRecursors : NameSet := {}

abbrev M := ReaderT Context <| StateRefT State IO

/-- Check if a `Name` still needs processing. If so, move it from `remaining` to `pending`. -/
def isTodo (name : Name) : M Bool := do
  let r := (← get).remaining
  if r.contains name then
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    return true
  else
    return false

/-- Use the current `Environment` to throw a `Kernel.Exception`. -/
def throwKernelException (ex : Kernel.Exception) : M Unit := do
  throw <| .userError <| (← ex.toMessageData {} |>.toString)

/-- Add a declaration, possibly throwing a `Kernel.Exception`. -/
def addDecl (d : Declaration) : M Unit := do
  match (← get).env.addDeclCore 0 d (cancelTk? := none) with
  | .ok env => modify fun s => { s with env := env }
  | .error ex => throwKernelException ex

mutual
/--
Check if a `Name` still needs to be processed (i.e. is in `remaining`).

If so, recursively replay any constants it refers to,
to ensure we add declarations in the right order.

The construct the `Declaration` from its stored `ConstantInfo`,
and add it to the environment.
-/
partial def replayConstant (name : Name) : M Unit := do
  if ← isTodo name then
    let some ci := (← read).newConstants[name]? | unreachable!
    replayConstants ci.getUsedConstantsAsSet
    -- Check that this name is still pending: a mutual block may have taken care of it.
    if (← get).pending.contains name then
      match ci with
      | .defnInfo   info =>
        addDecl (Declaration.defnDecl   info)
      | .thmInfo    info =>
        addDecl (Declaration.thmDecl    info)
      | .axiomInfo  info =>
        addDecl (Declaration.axiomDecl  info)
      | .opaqueInfo info =>
        addDecl (Declaration.opaqueDecl info)
      | .inductInfo info =>
        let lparams := info.levelParams
        let nparams := info.numParams
        let all ← info.all.mapM fun n => do pure <| ((← read).newConstants[n]!)
        for o in all do
          modify fun s =>
            { s with remaining := s.remaining.erase o.name, pending := s.pending.erase o.name }
        let ctorInfo ← all.mapM fun ci => do
          pure (ci, ← ci.inductiveVal!.ctors.mapM fun n => do
            pure ((← read).newConstants[n]!))
        -- Make sure we are really finished with the constructors.
        for (_, ctors) in ctorInfo do
          for ctor in ctors do
            replayConstants ctor.getUsedConstantsAsSet
        let types : List InductiveType := ctorInfo.map fun ⟨ci, ctors⟩ =>
          { name := ci.name
            type := ci.type
            ctors := ctors.map fun ci => { name := ci.name, type := ci.type } }
        addDecl (Declaration.inductDecl lparams nparams types false)
      -- We postpone checking constructors,
      -- and at the end make sure they are identical
      -- to the constructors generated when we replay the inductives.
      | .ctorInfo info =>
        modify fun s => { s with postponedConstructors := s.postponedConstructors.insert info.name }
      -- Similarly we postpone checking recursors.
      | .recInfo info =>
        modify fun s => { s with postponedRecursors := s.postponedRecursors.insert info.name }
      | .quotInfo _ =>
        addDecl (Declaration.quotDecl)
      modify fun s => { s with pending := s.pending.erase name }

/-- Replay a set of constants one at a time. -/
partial def replayConstants (names : NameSet) : M Unit := do
  for n in names do replayConstant n

end

/--
Check that all postponed constructors are identical to those generated
when we replayed the inductives.
-/
def checkPostponedConstructors : M Unit := do
  for ctor in (← get).postponedConstructors do
    match (← get).env.find? ctor, (← read).newConstants[ctor]? with
    | some (.ctorInfo info), some (.ctorInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid constructor {ctor}"
    | _, _ => throw <| IO.userError s!"No such constructor {ctor}"

/--
Check that all postponed recursors are identical to those generated
when we replayed the inductives.
-/
def checkPostponedRecursors : M Unit := do
  for ctor in (← get).postponedRecursors do
    match (← get).env.find? ctor, (← read).newConstants[ctor]? with
    | some (.recInfo info), some (.recInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid recursor {ctor}"
    | _, _ => throw <| IO.userError s!"No such recursor {ctor}"

end Replay

open Replay

/--
"Replay" some constants into an `Environment`, sending them to the kernel for checking.

Throws a `IO.userError` if the kernel rejects a constant,
or if there are malformed recursors or constructors for inductive types.
-/
def replay (newConstants : Std.HashMap Name ConstantInfo) (env : Kernel.Environment) : IO Kernel.Environment := do
  let mut remaining : NameSet := ∅
  for (n, ci) in newConstants.toList do
    -- We skip unsafe constants, and also partial constants.
    -- Later we may want to handle partial constants.
    if !ci.isUnsafe && !ci.isPartial then
      remaining := remaining.insert n
  let (_, s) ← StateRefT'.run (s := { env, remaining }) do
    ReaderT.run (r := { newConstants }) do
      for n in remaining do
        replayConstant n
      checkPostponedConstructors
      checkPostponedRecursors
  return s.env

end Lean.KReplay
open Lean System

def theoremName := `XuGap.Su2Construction.exchange_construction
def entry := `Su2Construction.Exchange
def statement := `XuGap.Su2Construction.ExchangeConstruction
def statementModules := [`Su2Construction.Definitions, `Su2Construction.Statement,
  `Su2Construction.Hits, `Su2Construction.CollarTerms, `Su2Construction.HaarStatement,
  `Su2Construction.Range, `Su2Construction.LocalStatement,
  `Su2Construction.CenterData, `Su2Construction.ProbeStatement, `Su2Construction.AxialStatement,
  `Su2Construction.TestData, `Su2Construction.TorusMove, `Su2Construction.TorusShift, `Su2Construction.TorusHaar, `Su2Construction.TorusMirror, `Su2Construction.TorusOperator, `Su2Construction.TorusReversal, `Su2Construction.AntiLift, `Su2Construction.MoveRow, `Su2Construction.MirrorRead, `Su2Construction.TimeData, `Su2Construction.WickData, `Su2Construction.DegreeData, `Su2Construction.InvariantData, `Su2Construction.SmearData, `Su2Construction.TestStatement, `Su2Construction.TimeStatement, `Su2Construction.ChartStatement, `Su2Construction.SmearStatement, `Su2Construction.TemporalStatement,
  `Su2Construction.DressData, `Su2Construction.DressMap, `Su2Construction.BoxData, `Su2Construction.BoxStatement, `Su2Construction.DressStatement, `Su2Construction.RadiusStatement, `Su2Construction.SpatialStatement,
  `Su2Thermal.Base,
  `Su2Thermal.Regulator,
  `Su2Thermal.Wilson,
  `Su2Thermal.Orientation,
  `Su2Thermal.Vacuum,
  `Su2Thermal.Sources,
  `Su2Thermal.Rotations,
  `Su2Thermal.TestData,
  `Su2Thermal.Moves,
  `Su2Thermal.Symmetry,
  `Su2Thermal.Transport,
  `Su2Thermal.Time,
  `Su2Thermal.Wick,
  `Su2Thermal.Invariant,
  `Su2Thermal.Smear,
  `Su2Thermal.Dress,
  `Su2Thermal.Cover,
  `Su2Thermal.Statement,
  `Su2Construction.ThermalStatement,
  `Su2Spatial.Cylinders,
  `Su2Spatial.Common,
  `Su2Spatial.Local,
  `Su2Spatial.FullSites,
  `Su2Spatial.Coordinates,
  `Su2Spatial.ThermalRows,
  `Su2Spatial.Iterated,
  `Su2Spatial.CellRow,
  `Su2Spatial.Completion,
  `Su2Spatial.Quasilocal,
  `Su2Spatial.Statement,
  `Su2Construction.ThermodynamicStatement,
  `Su2Mass.Data,
  `Su2Mass.Scale,
  `Su2Mass.Statement,
  `Su2Construction.EndpointStatement,
  `Su2Construction.Normalization,
  `Su2Construction.TestProducts,
  `Su2Block.Cells,
  `Su2Construction.WordLift,
  `Su2Construction.TestNorm,
  `Su2Construction.TestSeparation,
  `Su2Block.Free,
  `Su2Construction.TestIntegrable,
  `Su2Block.Separate,
  `Su2Block.Fiber,
  `Su2Block.Haar,
  `Su2Block.Borel,
  `Su2Block.Collapse,
  `Su2Block.Observable,
  `Su2Block.Tree,
  `Su2Block.Coisometry,
  `Su2Block.Internal,
  `Su2Block.Entries,
  `Su2Block.Mean,
  `Su2Block.GaugeTree,
  `Su2Block.Precision,
  `Su2Block.Centered,
  `Su2Block.Normal,
  `Su2Block.Mixed,
  `Su2Block.Operators,
  `Su2Block.Original,
  `Su2Block.Density,
  `Su2Block.Push,
  `Su2Block.Events,
  `Su2Block.Physical,
  `Su2Block.Statement,
  `Su2Construction.BlockingStatement,
  `Su2Iteration.Levels,
  `Su2Iteration.History,
  `Su2Iteration.Paths,
  `Su2Iteration.Left,
  `Su2Iteration.Variation,
  `Su2Iteration.Response,
  `Su2Iteration.Bilinear,
  `Su2Iteration.Microscopic,
  `Su2Iteration.Accumulate,
  `Su2Iteration.Entries,
  `Su2Iteration.Marks,
  `Su2Iteration.Images,
  `Su2Iteration.Mixed,
  `Su2Iteration.Regular,
  `Su2Iteration.WardBorel,
  `Su2Iteration.Conditional,
  `Su2Iteration.Divergence,
  `Su2Iteration.Remainder,
  `Su2Iteration.Transported,
  `Su2Iteration.Statement,
  `Su2Construction.IterationStatement,
  `Su2Construction.DressOperator,
  `Su2Joint.Factors,
  `Su2Joint.Atomic,
  `Su2Joint.Haar,
  `Su2Joint.Uniform,
  `Su2Joint.Noise,
  `Su2Joint.Contraction,
  `Su2Joint.Tags,
  `Su2Joint.SquareRoot,
  `Su2Joint.Conditional,
  `Su2Joint.Reference,
  `Su2Joint.RelativeKet,
  `Su2Joint.Borel,
  `Su2Joint.Image,
  `Su2Joint.Initial,
  `Su2Joint.Embedding,
  `Su2Joint.Extraction,
  `Su2Joint.TaggedFiber,
  `Su2Joint.Sources,
  `Su2Joint.SourceHit,
  `Su2Joint.SourceDensity,
  `Su2Joint.ReverseChain,
  `Su2Joint.Statement,
  `Su2Construction.JointStatement,
  `Su2Fine.Strip,
  `Su2Fine.TreeError,
  `Su2Fine.Energy,
  `Su2Fine.Neumann,
  `Su2Fine.Gradient,
  `Su2Fine.Cube,
  `Su2Fine.Lift,
  `Su2Fine.Comparison,
  `Su2Fine.JointAction,
  `Su2Fine.Statement,
  `Su2Construction.FineStatement,
  `Su2Weighted.Conjugate,
  `Su2Weighted.Slope,
  `Su2Weighted.Distance,
  `Su2Weighted.Cell,
  `Su2Weighted.Hamiltonian,
  `Su2Weighted.Cut,
  `Su2Weighted.Hilbert,
  `Su2Weighted.Dirac,
  `Su2Weighted.Trace,
  `Su2Weighted.Separate,
  `Su2Weighted.Links,
  `Su2Weighted.Route,
  `Su2Weighted.TreeChart,
  `Su2Weighted.Ball,
  `Su2Weighted.Support,
  `Su2Weighted.Marks,
  `Su2Weighted.Rotation,
  `Su2Weighted.AllOrders,
  `Su2Weighted.Flow,
  `Su2Weighted.MarkedCut,
  `Su2Weighted.Cycles,
  `Su2Weighted.Statement,
  `Su2Construction.WeightedStatement,
  `Su2Scalar.Segment,
  `Su2Scalar.Density,
  `Su2Scalar.Power,
  `Su2Scalar.Ratio,
  `Su2Scalar.Statement,
  `Su2Construction.ScalarStatement,
  `Su2Network.Distance,
  `Su2Network.Shell,
  `Su2Network.Walk,
  `Su2Network.Entry,
  `Su2Network.Rows,
  `Su2Network.Background,
  `Su2Network.Orientation,
  `Su2Network.Exponential,
  `Su2Network.Perturbation,
  `Su2Network.Hopping,
  `Su2Network.Wilson,
  `Su2Network.Slack,
  `Su2Network.Overlap,
  `Su2Network.Cell,
  `Su2Network.Tree,
  `Su2Network.Average,
  `Su2Network.Variation,
  `Su2Network.Radius,
  `Su2Network.Span,
  `Su2Network.Root,
  `Su2Network.Trace,
  `Su2Network.Collect,
  `Su2Network.Taylor,
  `Su2Network.Permutations,
  `Su2Network.Order,
  `Su2Network.Polynomial,
  `Su2Network.Fundamental,
  `Su2Network.Bracket,
  `Su2Network.Conjugation,
  `Su2Network.Statement,
  `Su2Construction.NetworkStatement,
  `Su2Construction.Tail,
  `Su2Construction.CenterLift,
  `Su2Block.Seam,
  `Su2Construction.CenterAction,
  `Su2Construction.CenterSupport,
  `Su2Construction.CenterSign,
  `Su2Construction.CenterPositive,
  `Su2Block.Spin,
  `Su2Joint.Energy,
  `Su2Fine.Adjoint,
  `Su2Fine.Chord,
  `Su2Fine.Support,
  `Su2Fine.Square,
  `Su2Fine.Wilson,
  `Su2Fine.Transfer,
  `Su2Schur.Ordered,
  `Su2Fine.Inverse,
  `Su2Schur.Auxiliary,
  `Su2Fine.Coercivity,
  `Su2Schur.Completing,
  `Su2Fine.Poincare,
  `Su2Fine.Pointwise,
  `Su2Weighted.Binomial,
  `Su2Weighted.Polar,
  `Su2Weighted.Lift,
  `Su2Weighted.WilsonChart,
  `Su2Weighted.AverageChart,
  `Su2Weighted.Chart,
  `Su2Weighted.Majorana,
  `Su2Schur.Scalar,
  `Su2Schur.Translation,
  `Su2Schur.Identity,
  `Su2Schur.Physical,
  `Su2Schur.Output,
  `Su2Network.Sparse,
  `Su2Schur.Spin,
  `Su2Schur.Complex,
  `Su2Schur.Resolvent,
  `Su2Schur.Route,
  `Su2Schur.Blocks,
  `Su2Schur.OpenSeries,
  `Su2Schur.Anchored,
  `Su2Schur.Endpoint,
  `Su2Schur.Transpose,
  `Su2Schur.Whole,
  `Su2Schur.Statement,
  `Su2Construction.SchurStatement,
  `Su2Joint.Reverse,
  `Su2Weighted.Inverse,
  `Su2Mass.VacuumProduct,
  `Su2Scalar.Reality,
  `Su2Scalar.Orientation,
  `Su2Scalar.Subtraction,
  `Su2Schur.Uniform,
  `Su2Quartic.Read,
  `Su2Quartic.Law,
  `Su2Quartic.Pairing,
  `Su2Quartic.Entries,
  `Su2Quartic.Exterior,
  `Su2Quartic.Partition,
  `Su2Quartic.Expectation,
  `Su2Quartic.Cumulant,
  `Su2Quartic.Covariance,
  `Su2Quartic.Decay,
  `Su2Quartic.PairBound,
  `Su2Quartic.Anchor,
  `Su2Quartic.Hybrid,
  `Su2Quartic.Difference,
  `Su2Quartic.Inverse,
  `Su2Quartic.SchurDifference,
  `Su2Quartic.Endpoints,
  `Su2Quartic.FiberChords,
  `Su2Quartic.HybridExtension,
  `Su2Quartic.Statement,
  `Su2Construction.QuarticStatement,
  `Su2Exchange.Connectivity,
  `Su2Exchange.Cancellation,
  `Su2Exchange.Criterion,
  `Su2Exchange.Branches,
  `Su2Exchange.GaugeLaw,
  `Su2Exchange.CellSlide,
  `Su2Exchange.Relate,
  `Su2Exchange.Changes,
  `Su2Exchange.Filling,
  `Su2Exchange.Rooted,
  `Su2Exchange.Coercive,
  `Su2Exchange.Peierls,
  `Su2Exchange.Surgery,
  `Su2Exchange.Guard,
  `Su2Exchange.FixedLinks,
  `Su2Exchange.ShellMass,
  `Su2Exchange.Transport,
  `Su2Exchange.Expansion,
  `Su2Exchange.FixedMean,
  `Su2Exchange.RowMass,
  `Su2Exchange.Quadratic,
  `Su2Exchange.Incidence,
  `Su2Exchange.Stiffness,
  `Su2Exchange.Taylor,
  `Su2Exchange.Combined,
  `Su2Exchange.AllFields,
  `Su2Exchange.Enlarged,
  `Su2Exchange.Choices,
  `Su2Exchange.ThermalLift,
  `Su2Exchange.GaugeCriterion,
  `Su2Exchange.Statement,
  `Su2Construction.ExchangeStatement]
def suppliers := [
  (`XuGap.Su2Construction.provePrescription, `Su2Construction.Finite),
  (`XuGap.Su2Construction.proveCompactGauge, `Su2Construction.Finite),
  (`XuGap.Su2Construction.proveOrientation, `Su2Construction.Finite),
  (`XuGap.Su2Construction.proveOrderedSources, `Su2Construction.Finite),
  (`XuGap.Su2Construction.proveFullWeight, `Su2Construction.Finite),
  (`XuGap.Su2Construction.proveAuxiliaryRemoval, `Su2Construction.Finite),
  (`XuGap.Su2Construction.proveNormalization, `Su2Construction.Finite),
  (`XuGap.Su2Construction.finite_stage, `Su2Construction.Finite),
  (`XuGap.Su2Construction.finite_construction, `Su2Construction.Finite),
  (`XuGap.Su2Construction.proveHaarLaw, `Su2Construction.Regulated),
  (`XuGap.Su2Construction.regulated_construction, `Su2Construction.Regulated),
  (`XuGap.Su2Construction.proveLocalityLaw, `Su2Construction.Microscopic),
  (`XuGap.Su2Construction.microscopic_construction, `Su2Construction.Microscopic),
  (`XuGap.Su2Construction.proveCenterLaw, `Su2Construction.Axial),
  (`XuGap.Su2Construction.proveAxialLaw, `Su2Construction.Axial),
  (`XuGap.Su2Construction.provePhysicalAxialLaw, `Su2Construction.Axial),
  (`XuGap.Su2Construction.axial_construction, `Su2Construction.Axial),
  (`XuGap.Su2Construction.proveTestLaw, `Su2Construction.Temporal),
  (`XuGap.Su2Construction.proveTimeLaw, `Su2Construction.Temporal),
  (`XuGap.Su2Construction.proveChartLaw, `Su2Construction.Temporal),
  (`XuGap.Su2Construction.proveSmearLaw, `Su2Construction.Temporal),
  (`XuGap.Su2Construction.temporal_construction, `Su2Construction.Temporal),
  (`XuGap.Su2Construction.proveBoxLaw, `Su2Construction.Spatial),
  (`XuGap.Su2Construction.proveDressLaw, `Su2Construction.Spatial),
  (`XuGap.Su2Construction.proveRadiusLaw, `Su2Construction.Spatial),
  (`XuGap.Su2Construction.spatial_construction, `Su2Construction.Spatial),
  (`Thermal.Su2Construction.proveTestLaw, `Su2Thermal.Proof),
  (`Thermal.Su2Construction.proveTimeLaw, `Su2Thermal.Proof),
  (`Thermal.Su2Construction.proveChartLaw, `Su2Thermal.Proof),
  (`Thermal.Su2Construction.proveSmearLaw, `Su2Thermal.Proof),
  (`Thermal.Su2Construction.proveBoxLaw, `Su2Thermal.Proof),
  (`Thermal.Su2Construction.proveDressLaw, `Su2Thermal.Proof),
  (`Thermal.Su2Construction.proveRadiusLaw, `Su2Thermal.Proof),
  (`Thermal.Su2Construction.square_shift, `Su2Construction.Thermal),
  (`Thermal.Su2Construction.square_kernel, `Su2Construction.Thermal),
  (`Thermal.Su2Construction.square_vacuum, `Su2Construction.Thermal),
  (`Thermal.Su2Construction.square_partition, `Su2Construction.Thermal),
  (`Thermal.Su2Construction.square_field, `Su2Construction.Thermal),
  (`Thermal.Su2Construction.square_density, `Su2Construction.Thermal),
  (`Thermal.Su2Construction.square_integral, `Su2Construction.Thermal),
  (`Thermal.Su2Construction.proveSquareLaw, `Su2Construction.Thermal),
  (`Thermal.Su2Construction.proveThermalLaw, `Su2Construction.Thermal),
  (`Thermal.Su2Construction.proveThermalApproximation, `Su2Construction.Thermal),
  (`XuGap.Su2Construction.thermal_construction, `Su2Construction.Thermal),
  (`Thermal.Su2Construction.proveSpatialTestLaw, `Su2Spatial.Proof),
  (`Thermal.Su2Construction.proveCellTestLaw, `Su2Spatial.Proof),
  (`Thermal.Su2Construction.proveQuasilocalLaw, `Su2Spatial.Proof),
  (`Thermal.Su2Construction.proveSpatialLimitLaw, `Su2Spatial.Proof),
  (`Thermal.Su2Construction.proveThermalLimitLaw, `Su2Spatial.Proof),
  (`Thermal.Su2Construction.proveMarginalLaw, `Su2Spatial.Proof),
  (`Thermal.Su2Construction.common_subsequence, `Su2Spatial.Common),
  (`Thermal.Su2Construction.patch_subsequence, `Su2Spatial.Diagonal),
  (`Thermal.Su2Construction.thermal_subsequence, `Su2Spatial.Extraction),
  (`Thermal.Su2Construction.two_extractions, `Su2Spatial.Extraction),
  (`Thermal.Su2Construction.spatialFamily.extended, `Su2Spatial.Extension),
  (`Thermal.Su2Construction.commonThermal.extended, `Su2Spatial.Extension),
  (`Thermal.Su2Construction.commonThermal.qdefect, `Su2Spatial.QuasiReading),
  (`Thermal.Su2Construction.uniform_borel, `Su2Spatial.Marginal),
  (`Thermal.Su2Construction.commonThermal.smear, `Su2Spatial.LimitSeries),
  (`Thermal.Su2Construction.uniformLimit.dress, `Su2Spatial.FullOverlap),
  (`XuGap.Su2Construction.proveInfiniteVolume, `Su2Construction.Thermodynamic),
  (`XuGap.Su2Construction.thermodynamic_construction, `Su2Construction.Thermodynamic),
  (`XuGap.Su2Construction.proveMassEndpoint, `Su2Mass.Proof),
  (`XuGap.Su2Construction.polynomial_endpoint, `Su2Mass.Polynomial),
  (`XuGap.Su2Construction.source_endpoint, `Su2Mass.Polynomial),
  (`XuGap.Su2Construction.residual_endpoint, `Su2Mass.Polynomial),
  (`XuGap.Su2Construction.coefficient_array, `Su2Mass.Array),
  (`XuGap.Su2Construction.array_limit, `Su2Mass.Array),
  (`XuGap.Su2Construction.saturated_endpoint, `Su2Mass.Saturated),
  (`XuGap.Su2Construction.vacuum_product, `Su2Mass.VacuumProduct),
  (`XuGap.Su2Construction.normalized_difference, `Su2Mass.Variation),
  (`XuGap.Su2Construction.variation, `Su2Mass.Variation),
  (`XuGap.Su2Construction.mass_endpoint, `Su2Mass.Convergence),
  (`XuGap.Su2Construction.polynomial_rate, `Su2Mass.Rate),
  (`XuGap.Su2Construction.stage_limit, `Su2Mass.Rate),
  (`XuGap.Su2Construction.partition_increasing, `Su2Mass.Monotone),
  (`XuGap.Su2Construction.partition_difference, `Su2Mass.Monotone),
  (`XuGap.Su2Construction.endpoint_construction, `Su2Construction.Endpoint),
  (`XuGap.Su2Construction.Block.proveHaarBlock, `Su2Block.Proof),
  (`XuGap.Su2Construction.Block.proveAverageLaw, `Su2Block.Proof),
  (`XuGap.Su2Construction.Block.proveMajoranaBlock, `Su2Block.Proof),
  (`XuGap.Su2Construction.Block.proveImageLaw, `Su2Block.Proof),
  (`XuGap.Su2Construction.Block.coordinates_haar, `Su2Block.Haar),
  (`XuGap.Su2Construction.Block.haar_formula, `Su2Block.Haar),
  (`XuGap.Su2Construction.Block.all_fibers, `Su2Block.Fiber),
  (`XuGap.Su2Construction.Block.rebuild_solved, `Su2Block.Fiber),
  (`XuGap.Su2Construction.Block.gaussian_contract, `Su2Block.Gaussian),
  (`XuGap.Su2Construction.Block.gaussian_wick, `Su2Block.Centered),
  (`XuGap.Su2Construction.Block.noise_berezin, `Su2Block.Noise),
  (`XuGap.Su2Construction.Block.kernel_identity, `Su2Block.Noise),
  (`XuGap.Su2Construction.Block.translation, `Su2Block.Translation),
  (`XuGap.Su2Construction.Block.average_orthogonal, `Su2Block.Coisometry),
  (`XuGap.Su2Construction.Block.average_charge, `Su2Block.Coisometry),
  (`XuGap.Su2Construction.Block.mean_gauge, `Su2Block.Gauge),
  (`XuGap.Su2Construction.Block.block_density, `Su2Block.Push),
  (`XuGap.Su2Construction.Block.block_total, `Su2Block.Push),
  (`XuGap.Su2Construction.Block.retained, `Su2Block.Push),
  (`XuGap.Su2Construction.Block.image_read, `Su2Block.Physical),
  (`XuGap.Su2Construction.Block.image_partition, `Su2Block.Physical),
  (`XuGap.Su2Construction.Block.image_sources, `Su2Block.Physical),
  (`XuGap.Su2Construction.Block.image_measured, `Su2Block.Physical),
  (`XuGap.Su2Construction.Block.saturated_image, `Su2Block.Detection),
  (`XuGap.Su2Construction.proveBlockingLaw, `Su2Construction.Blocking),
  (`XuGap.Su2Construction.blocking_construction, `Su2Construction.Blocking),
  (`XuGap.Su2Construction.Block.provePathLaw, `Su2Iteration.Proof),
  (`XuGap.Su2Construction.Block.proveDilationLaw, `Su2Iteration.Proof),
  (`XuGap.Su2Construction.Block.proveCompositionLaw, `Su2Iteration.Proof),
  (`XuGap.Su2Construction.Block.proveRetainedLaw, `Su2Iteration.Proof),
  (`XuGap.Su2Construction.Block.proveTransportLaw, `Su2Iteration.Proof),
  (`XuGap.Su2Construction.Block.edges_walk, `Su2Iteration.Paths),
  (`XuGap.Su2Construction.Block.edges_path, `Su2Iteration.Paths),
  (`XuGap.Su2Construction.Block.edges_sign, `Su2Iteration.Paths),
  (`XuGap.Su2Construction.Block.hierarchical_orthogonal, `Su2Iteration.Products),
  (`XuGap.Su2Construction.Block.hierarchical_charge, `Su2Iteration.Products),
  (`XuGap.Su2Construction.Block.dilation_scale, `Su2Iteration.Products),
  (`XuGap.Su2Construction.Block.hierarchical_entry, `Su2Iteration.Entries),
  (`XuGap.Su2Construction.Block.dilation_gauge, `Su2Iteration.Entries),
  (`XuGap.Su2Construction.Block.compose_pull, `Su2Iteration.Compose),
  (`XuGap.Su2Construction.Block.chain_pull, `Su2Iteration.Accumulate),
  (`XuGap.Su2Construction.Block.chain_translation, `Su2Iteration.Accumulate),
  (`XuGap.Su2Construction.Block.chain_normalization, `Su2Iteration.Accumulate),
  (`XuGap.Su2Construction.Block.chain_centered, `Su2Iteration.Accumulate),
  (`XuGap.Su2Construction.Block.split_kernel, `Su2Iteration.Mixed),
  (`XuGap.Su2Construction.Block.mixed_pair, `Su2Iteration.Mixed),
  (`XuGap.Su2Construction.Block.mixed_reverse, `Su2Iteration.Mixed),
  (`XuGap.Su2Construction.Block.split_image, `Su2Iteration.Split),
  (`XuGap.Su2Construction.Block.split_links, `Su2Iteration.Split),
  (`XuGap.Su2Construction.Block.split_average, `Su2Iteration.Split),
  (`XuGap.Su2Construction.Block.History.entries, `Su2Iteration.Fibers),
  (`XuGap.Su2Construction.Block.nested_integral, `Su2Iteration.Fibers),
  (`XuGap.Su2Construction.Block.iterated_physical, `Su2Iteration.Images),
  (`XuGap.Su2Construction.Block.iterated_event, `Su2Iteration.Images),
  (`XuGap.Su2Construction.Block.inserted_fiber, `Su2Iteration.Marks),
  (`XuGap.Su2Construction.Block.inserted_integral, `Su2Iteration.Marks),
  (`XuGap.Su2Construction.Block.trace_identity, `Su2Iteration.Variation),
  (`XuGap.Su2Construction.Block.actual_bilinear, `Su2Iteration.Bilinear),
  (`XuGap.Su2Construction.Block.microscopic_ward, `Su2Iteration.Microscopic),
  (`XuGap.Su2Construction.Block.microscopic_change, `Su2Iteration.Microscopic),
  (`XuGap.Su2Construction.Block.current_identity, `Su2Iteration.Current),
  (`XuGap.Su2Construction.Block.chain_variation, `Su2Iteration.Current),
  (`XuGap.Su2Construction.Block.conditional_change, `Su2Iteration.Conditional),
  (`XuGap.Su2Construction.Block.conditional_ward, `Su2Iteration.Conditional),
  (`XuGap.Su2Construction.Block.current_read, `Su2Iteration.Remainder),
  (`XuGap.Su2Construction.Block.divergence, `Su2Iteration.Divergence),
  (`XuGap.Su2Construction.Block.marked_change, `Su2Iteration.Transported),
  (`XuGap.Su2Construction.Block.marked_ward, `Su2Iteration.Transported),
  (`XuGap.Su2Construction.Block.final_ward, `Su2Iteration.Transported),
  (`XuGap.Su2Construction.proveIterationLaw, `Su2Construction.Iteration),
  (`XuGap.Su2Construction.iteration_construction, `Su2Construction.Iteration),
  (`XuGap.Su2Construction.Joint.complete_fiber, `Su2Joint.AllSources),
  (`XuGap.Su2Construction.Joint.complete_tower, `Su2Joint.AllSources),
  (`XuGap.Su2Construction.Joint.decomposable, `Su2Joint.Atomic),
  (`XuGap.Su2Construction.Joint.nonnegative, `Su2Joint.Atomic),
  (`XuGap.Su2Construction.Joint.center_word, `Su2Joint.Centered),
  (`XuGap.Su2Construction.Joint.center_cost, `Su2Joint.Centered),
  (`XuGap.Su2Construction.Joint.bump_bound, `Su2Joint.Collar),
  (`XuGap.Su2Construction.Joint.collar_bound, `Su2Joint.Collar),
  (`XuGap.Su2Construction.Joint.gauge_bound, `Su2Joint.Collar),
  (`XuGap.Su2Construction.Joint.loaded_physical, `Su2Joint.Complete),
  (`XuGap.Su2Construction.Joint.complete_cost, `Su2Joint.Complete),
  (`XuGap.Su2Construction.Joint.conditional_bound, `Su2Joint.Conditional),
  (`XuGap.Su2Construction.Joint.tagged_bound, `Su2Joint.Conditional),
  (`XuGap.Su2Construction.Joint.gaussian_contraction, `Su2Joint.Contraction),
  (`XuGap.Su2Construction.Joint.supporting, `Su2Joint.Dual),
  (`XuGap.Su2Construction.Joint.tag_embedding, `Su2Joint.Embedding),
  (`XuGap.Su2Construction.Joint.tagged_coefficient, `Su2Joint.Extraction),
  (`XuGap.Su2Construction.Joint.push_physical, `Su2Joint.Image),
  (`XuGap.Su2Construction.Joint.push_cost, `Su2Joint.Image),
  (`XuGap.Su2Construction.Joint.tagged_cost, `Su2Joint.Image),
  (`XuGap.Su2Construction.Joint.tower_cost, `Su2Joint.Image),
  (`XuGap.Su2Construction.Joint.tower_physical, `Su2Joint.Image),
  (`XuGap.Su2Construction.Joint.extensive, `Su2Joint.Image),
  (`XuGap.Su2Construction.Joint.exact_read, `Su2Joint.Initial),
  (`XuGap.Su2Construction.Joint.actual_physical, `Su2Joint.Initial),
  (`XuGap.Su2Construction.Joint.multiply_physical, `Su2Joint.Initial),
  (`XuGap.Su2Construction.Joint.multiply_cost, `Su2Joint.Initial),
  (`XuGap.Su2Construction.Joint.exterior_one, `Su2Joint.Norm),
  (`XuGap.Su2Construction.Joint.exterior_gen, `Su2Joint.Norm),
  (`XuGap.Su2Construction.Joint.exterior_add, `Su2Joint.Norm),
  (`XuGap.Su2Construction.Joint.exterior_mul, `Su2Joint.Norm),
  (`XuGap.Su2Construction.Joint.exterior_scale, `Su2Joint.Norm),
  (`XuGap.Su2Construction.Joint.exterior_separates, `Su2Joint.Norm),
  (`XuGap.Su2Construction.Joint.difference_norm, `Su2Joint.Pencil),
  (`XuGap.Su2Construction.Joint.difference_small, `Su2Joint.Pencil),
  (`XuGap.Su2Construction.Joint.all_mass, `Su2Joint.Price),
  (`XuGap.Su2Construction.Joint.sharp_cost, `Su2Joint.Price),
  (`XuGap.Su2Construction.Joint.tower_actual_cost, `Su2Joint.Price),
  (`XuGap.Su2Construction.Joint.proveExteriorLaw, `Su2Joint.Proof),
  (`XuGap.Su2Construction.Joint.proveGaussianLaw, `Su2Joint.Proof),
  (`XuGap.Su2Construction.Joint.proveDensityLaw, `Su2Joint.Proof),
  (`XuGap.Su2Construction.Joint.proveSourceLaw, `Su2Joint.Proof),
  (`XuGap.Su2Construction.Joint.proveRescalingLaw, `Su2Joint.Proof),
  (`XuGap.Su2Construction.Joint.spread_energy, `Su2Joint.Radius),
  (`XuGap.Su2Construction.Joint.strict_radius, `Su2Joint.Radius),
  (`XuGap.Su2Construction.Joint.radius_two, `Su2Joint.Radius),
  (`XuGap.Su2Construction.Joint.reference_ordered, `Su2Joint.Reference),
  (`XuGap.Su2Construction.Joint.reference_unit, `Su2Joint.Reference),
  (`XuGap.Su2Construction.Joint.reference_pair, `Su2Joint.Reference),
  (`XuGap.Su2Construction.Joint.stationary, `Su2Joint.Reference),
  (`XuGap.Su2Construction.Joint.original, `Su2Joint.RelativeKet),
  (`XuGap.Su2Construction.Joint.row_loss, `Su2Joint.Rescale),
  (`XuGap.Su2Construction.Joint.degree_loss, `Su2Joint.Rescale),
  (`XuGap.Su2Construction.Joint.pair_matrix, `Su2Joint.Rescale),
  (`XuGap.Su2Construction.Joint.reverse_matrix, `Su2Joint.Reverse),
  (`XuGap.Su2Construction.Joint.back_transfer, `Su2Joint.ReverseChain),
  (`XuGap.Su2Construction.Joint.back_bound, `Su2Joint.ReverseChain),
  (`XuGap.Su2Construction.Joint.back_chart, `Su2Joint.ReverseChain),
  (`XuGap.Su2Construction.Joint.back_row, `Su2Joint.ReverseChain),
  (`XuGap.Su2Construction.Joint.supplied_order, `Su2Joint.SourceOrder),
  (`XuGap.Su2Construction.Joint.projection_square, `Su2Joint.SquareRoot),
  (`XuGap.Su2Construction.Joint.projection_real, `Su2Joint.SquareRoot),
  (`XuGap.Su2Construction.Joint.spread_square, `Su2Joint.SquareRoot),
  (`XuGap.Su2Construction.Joint.recorded_extract, `Su2Joint.TaggedFiber),
  (`XuGap.Su2Construction.Joint.recorded_physical, `Su2Joint.TaggedFiber),
  (`XuGap.Su2Construction.Joint.transfer, `Su2Joint.Transfer),
  (`XuGap.Su2Construction.Joint.uniform_finite, `Su2Joint.Uniform),
  (`XuGap.Su2Construction.Joint.uniform_nonneg, `Su2Joint.Uniform),
  (`XuGap.Su2Construction.Joint.uniform_add, `Su2Joint.Uniform),
  (`XuGap.Su2Construction.Joint.uniform_mul, `Su2Joint.Uniform),
  (`XuGap.Su2Construction.Joint.uniform_scale, `Su2Joint.Uniform),
  (`XuGap.Su2Construction.Joint.uniform_separates, `Su2Joint.Uniform),
  (`XuGap.Su2Construction.Joint.uniform_haar, `Su2Joint.Uniform),
  (`XuGap.Su2Construction.Joint.weight_cost, `Su2Joint.Volume),
  (`XuGap.Su2Construction.proveJointLaw, `Su2Construction.Joint),
  (`XuGap.Su2Construction.joint_construction, `Su2Construction.Joint),
  (`XuGap.Su2Construction.Fine.sharp_chord, `Su2Fine.Chord),
  (`XuGap.Su2Construction.Fine.compare_norm, `Su2Fine.Comparison),
  (`XuGap.Su2Construction.Fine.cube_bound, `Su2Fine.Cube),
  (`XuGap.Su2Construction.Fine.all_cells, `Su2Fine.Cube),
  (`XuGap.Su2Construction.Fine.wilson_form, `Su2Fine.Gradient),
  (`XuGap.Su2Construction.Fine.gradient_upper, `Su2Fine.Gradient),
  (`XuGap.Su2Construction.Fine.undo, `Su2Fine.JointAction),
  (`XuGap.Su2Construction.Fine.change_tests, `Su2Fine.JointAction),
  (`XuGap.Su2Construction.Fine.fine_part, `Su2Fine.JointAction),
  (`XuGap.Su2Construction.Fine.centered_action, `Su2Fine.JointAction),
  (`XuGap.Su2Construction.Fine.actual_integral, `Su2Fine.JointAction),
  (`XuGap.Su2Construction.Fine.lifted_precision, `Su2Fine.Lift),
  (`XuGap.Su2Construction.Fine.lifted_form, `Su2Fine.Lift),
  (`XuGap.Su2Construction.Fine.line_identity, `Su2Fine.Neumann),
  (`XuGap.Su2Construction.Fine.cell_bound, `Su2Fine.Poincare),
  (`XuGap.Su2Construction.Fine.all_admitted, `Su2Fine.Poincare),
  (`XuGap.Su2Construction.Fine.dimensions, `Su2Fine.Pointwise),
  (`XuGap.Su2Construction.Fine.full_skew, `Su2Fine.Pointwise),
  (`XuGap.Su2Construction.Fine.accretive, `Su2Fine.Pointwise),
  (`XuGap.Su2Construction.Fine.all_fibers, `Su2Fine.Pointwise),
  (`XuGap.Su2Construction.Fine.proveWilsonLaw, `Su2Fine.Proof),
  (`XuGap.Su2Construction.Fine.proveCellLaw, `Su2Fine.Proof),
  (`XuGap.Su2Construction.Fine.proveLiftLaw, `Su2Fine.Proof),
  (`XuGap.Su2Construction.Fine.proveFineInverseLaw, `Su2Fine.Proof),
  (`XuGap.Su2Construction.Fine.inside, `Su2Fine.Square),
  (`XuGap.Su2Construction.Fine.face_chord, `Su2Fine.Support),
  (`XuGap.Su2Construction.Fine.closed_switch, `Su2Fine.Support),
  (`XuGap.Su2Construction.Fine.shifted_overlap, `Su2Fine.Transfer),
  (`XuGap.Su2Construction.Fine.error_square, `Su2Fine.TreeError),
  (`XuGap.Su2Construction.Fine.tree_error, `Su2Fine.TreeError),
  (`XuGap.Su2Construction.Fine.sharp_slack, `Su2Fine.Wilson),
  (`XuGap.Su2Construction.Fine.wilson_interval, `Su2Fine.Wilson),
  (`XuGap.Su2Construction.proveFineLaw, `Su2Construction.Fine),
  (`XuGap.Su2Construction.fine_construction, `Su2Construction.Fine),
  (`XuGap.Su2Construction.Weighted.marked_adjoint, `Su2Weighted.Adjoints),
  (`XuGap.Su2Construction.Weighted.loss_eq, `Su2Weighted.AllOrders),
  (`XuGap.Su2Construction.Weighted.marked_wilson, `Su2Weighted.AllPhysical),
  (`XuGap.Su2Construction.Weighted.marked_dirac, `Su2Weighted.AllPhysical),
  (`XuGap.Su2Construction.Weighted.marked_average, `Su2Weighted.AllPhysical),
  (`XuGap.Su2Construction.Weighted.marked_lift, `Su2Weighted.AllPhysical),
  (`XuGap.Su2Construction.Weighted.width_pos, `Su2Weighted.Ball),
  (`XuGap.Su2Construction.Weighted.full_actual, `Su2Weighted.Ball),
  (`XuGap.Su2Construction.Weighted.avg_control, `Su2Weighted.Ball),
  (`XuGap.Su2Construction.Weighted.chart_inverse, `Su2Weighted.Chart),
  (`XuGap.Su2Construction.Weighted.response_cycle, `Su2Weighted.Cycles),
  (`XuGap.Su2Construction.Weighted.analytic_ball, `Su2Weighted.Holomorphic),
  (`XuGap.Su2Construction.Weighted.simultaneous, `Su2Weighted.Inverse),
  (`XuGap.Su2Construction.Weighted.true_reverse, `Su2Weighted.Links),
  (`XuGap.Su2Construction.Weighted.actual_reverse, `Su2Weighted.Links),
  (`XuGap.Su2Construction.Weighted.hop_actual, `Su2Weighted.Links),
  (`XuGap.Su2Construction.Weighted.hop_transpose, `Su2Weighted.Links),
  (`XuGap.Su2Construction.Weighted.wilson_actual, `Su2Weighted.Links),
  (`XuGap.Su2Construction.Weighted.marked_majorana, `Su2Weighted.Majorana),
  (`XuGap.Su2Construction.Weighted.marked_average_decay, `Su2Weighted.MarkedCut),
  (`XuGap.Su2Construction.Weighted.marked_inverse_decay, `Su2Weighted.MarkedCut),
  (`XuGap.Su2Construction.Weighted.trace_wilson, `Su2Weighted.MarkedDifference),
  (`XuGap.Su2Construction.Weighted.avg_path, `Su2Weighted.PathMarks),
  (`XuGap.Su2Construction.Weighted.polarity_change, `Su2Weighted.Polar),
  (`XuGap.Su2Construction.Weighted.proveLinkLaw, `Su2Weighted.Proof),
  (`XuGap.Su2Construction.Weighted.proveConjugationLaw, `Su2Weighted.Proof),
  (`XuGap.Su2Construction.Weighted.proveMarkLaw, `Su2Weighted.Proof),
  (`XuGap.Su2Construction.Weighted.proveIdealLaw, `Su2Weighted.Proof),
  (`XuGap.Su2Construction.Weighted.at_field, `Su2Weighted.Rotation),
  (`XuGap.Su2Construction.Weighted.word_actual, `Su2Weighted.Route),
  (`XuGap.Su2Construction.Weighted.route_length, `Su2Weighted.Route),
  (`XuGap.Su2Construction.Weighted.route_cell, `Su2Weighted.Route),
  (`XuGap.Su2Construction.Weighted.separated_average, `Su2Weighted.Separate),
  (`XuGap.Su2Construction.Weighted.separated_inverse, `Su2Weighted.Separate),
  (`XuGap.Su2Construction.Weighted.avg_response, `Su2Weighted.TraceLift),
  (`XuGap.Su2Construction.Weighted.full_response, `Su2Weighted.TraceLift),
  (`XuGap.Su2Construction.Weighted.inverse_response, `Su2Weighted.TraceLift),
  (`XuGap.Su2Construction.Weighted.avg_actual, `Su2Weighted.TreeChart),
  (`XuGap.Su2Construction.proveWeightedLaw, `Su2Construction.Weighted),
  (`XuGap.Su2Construction.weighted_construction, `Su2Construction.Weighted),
  (`XuGap.Su2Construction.Scalar.log_bounds, `Su2Scalar.Density),
  (`XuGap.Su2Construction.Scalar.flat_subtracted, `Su2Scalar.Density),
  (`XuGap.Su2Construction.Scalar.density_bound, `Su2Scalar.Density),
  (`XuGap.Su2Construction.Scalar.det_series, `Su2Scalar.Exponential),
  (`XuGap.Su2Construction.Scalar.det_jacobi, `Su2Scalar.Jacobi),
  (`XuGap.Su2Construction.Scalar.segment_real, `Su2Scalar.Orientation),
  (`XuGap.Su2Construction.Scalar.segment_positive, `Su2Scalar.Orientation),
  (`XuGap.Su2Construction.Scalar.positive, `Su2Scalar.Orientation),
  (`XuGap.Su2Construction.Scalar.series_deriv, `Su2Scalar.Power),
  (`XuGap.Su2Construction.Scalar.provePositiveLaw, `Su2Scalar.Proof),
  (`XuGap.Su2Construction.Scalar.proveFlatLaw, `Su2Scalar.Proof),
  (`XuGap.Su2Construction.Scalar.proveExpansionLaw, `Su2Scalar.Proof),
  (`XuGap.Su2Construction.Scalar.relative_bound, `Su2Scalar.Ratio),
  (`XuGap.Su2Construction.Scalar.relative_real, `Su2Scalar.Ratio),
  (`XuGap.Su2Construction.Scalar.det_ratio, `Su2Scalar.Ratio),
  (`XuGap.Su2Construction.Scalar.physical_series, `Su2Scalar.Ratio),
  (`XuGap.Su2Construction.Scalar.lifted_fixed, `Su2Scalar.Reality),
  (`XuGap.Su2Construction.Scalar.segment_skew, `Su2Scalar.Segment),
  (`XuGap.Su2Construction.Scalar.segment_unit, `Su2Scalar.Segment),
  (`XuGap.Su2Construction.Scalar.lift_size, `Su2Scalar.Size),
  (`XuGap.Su2Construction.Scalar.reassemble, `Su2Scalar.Subtraction),
  (`XuGap.Su2Construction.Scalar.normalized_factor, `Su2Scalar.Subtraction),
  (`XuGap.Su2Construction.Scalar.normalize_noise, `Su2Scalar.Subtraction),
  (`XuGap.Su2Construction.proveScalarLaw, `Su2Construction.Scalar),
  (`XuGap.Su2Construction.scalar_construction, `Su2Construction.Scalar),
  (`XuGap.Su2Construction.Network.basis_bracket, `Su2Network.Bracket),
  (`XuGap.Su2Construction.Network.conjugation, `Su2Network.Conjugation),
  (`XuGap.Su2Construction.Network.chart_adjoint, `Su2Network.Conjugation),
  (`XuGap.Su2Construction.Network.real_chart, `Su2Network.Conjugation),
  (`XuGap.Su2Construction.Network.startSU2, `Su2Network.Conjugation),
  (`XuGap.Su2Construction.Network.det_exp_two, `Su2Network.Fundamental),
  (`XuGap.Su2Construction.Network.generator_skew, `Su2Network.Orientation),
  (`XuGap.Su2Construction.Network.generator_norm, `Su2Network.Orientation),
  (`XuGap.Su2Construction.Network.span_skew, `Su2Network.Orientation),
  (`XuGap.Su2Construction.Network.move_reverse, `Su2Network.Orientation),
  (`XuGap.Su2Construction.Network.vertex_permutations, `Su2Network.Permutations),
  (`XuGap.Su2Construction.Network.log_zero, `Su2Network.Physical),
  (`XuGap.Su2Construction.Network.physical_power, `Su2Network.Physical),
  (`XuGap.Su2Construction.Network.uniform_vertices, `Su2Network.Physical),
  (`XuGap.Su2Construction.Network.homogeneous_sum, `Su2Network.Polynomial),
  (`XuGap.Su2Construction.Network.proveRealChartLaw, `Su2Network.Proof),
  (`XuGap.Su2Construction.Network.proveSeriesLaw, `Su2Network.Proof),
  (`XuGap.Su2Construction.Network.proveRootedLaw, `Su2Network.Proof),
  (`XuGap.Su2Construction.Network.room, `Su2Network.Radius),
  (`XuGap.Su2Construction.Network.rooted_tail, `Su2Network.Remainder),
  (`XuGap.Su2Construction.Network.first_four, `Su2Network.Remainder),
  (`XuGap.Su2Construction.Network.extent_realized, `Su2Network.Span),
  (`XuGap.Su2Construction.Network.power_series, `Su2Network.Taylor),
  (`XuGap.Su2Construction.Network.logarithm_local, `Su2Network.Trace),
  (`XuGap.Su2Construction.Network.relative_rows, `Su2Network.Variation),
  (`XuGap.Su2Construction.proveNetworkLaw, `Su2Construction.Network),
  (`XuGap.Su2Construction.network_construction, `Su2Construction.Network),
  (`XuGap.Su2Construction.Schur.Budget.tail, `Su2Schur.Anchored),
  (`XuGap.Su2Construction.Schur.Budget.degree, `Su2Schur.Anchored),
  (`XuGap.Su2Construction.Schur.chart_bounds, `Su2Schur.Ball),
  (`XuGap.Su2Construction.Schur.physical_blocks, `Su2Schur.Blocks),
  (`XuGap.Su2Construction.Schur.full_source, `Su2Schur.Identity),
  (`XuGap.Su2Construction.Schur.source_pair, `Su2Schur.Identity),
  (`XuGap.Su2Construction.Schur.forward, `Su2Schur.Kernel),
  (`XuGap.Su2Construction.Schur.backward, `Su2Schur.Kernel),
  (`XuGap.Su2Construction.Schur.fine_integration, `Su2Schur.Output),
  (`XuGap.Su2Construction.Schur.pointwise_image, `Su2Schur.Output),
  (`XuGap.Su2Construction.Schur.fiber_image, `Su2Schur.Output),
  (`XuGap.Su2Construction.Schur.recover_word, `Su2Schur.Output),
  (`XuGap.Su2Construction.Schur.augmented_physical, `Su2Schur.Physical),
  (`XuGap.Su2Construction.Schur.physical_unit, `Su2Schur.Physical),
  (`XuGap.Su2Construction.Schur.response_physical, `Su2Schur.Physical),
  (`XuGap.Su2Construction.Schur.reduced_physical, `Su2Schur.Physical),
  (`XuGap.Su2Construction.Schur.response_bound, `Su2Schur.Physical),
  (`XuGap.Su2Construction.Schur.reduced_bound, `Su2Schur.Physical),
  (`XuGap.Su2Construction.Schur.proveGrassmannLaw, `Su2Schur.Proof),
  (`XuGap.Su2Construction.Schur.proveModeLaw, `Su2Schur.Proof),
  (`XuGap.Su2Construction.Schur.proveCoefficientLaw, `Su2Schur.Proof),
  (`XuGap.Su2Construction.Schur.proveKernelLaw, `Su2Schur.Proof),
  (`XuGap.Su2Construction.Schur.proveOutputChartLaw, `Su2Schur.Proof),
  (`XuGap.Su2Construction.Schur.route_realized, `Su2Schur.Route),
  (`XuGap.Su2Construction.Schur.route_lower, `Su2Schur.Route),
  (`XuGap.Su2Construction.Schur.common_radius, `Su2Schur.Together),
  (`XuGap.Su2Construction.Schur.simultaneous, `Su2Schur.Together),
  (`XuGap.Su2Construction.Schur.transposed_blocks, `Su2Schur.Transpose),
  (`XuGap.Su2Construction.Schur.word_bound, `Su2Schur.Uniform),
  (`XuGap.Su2Construction.Schur.left_tags, `Su2Schur.Uniform),
  (`XuGap.Su2Construction.Schur.all_coefficients, `Su2Schur.Uniform),
  (`XuGap.Su2Construction.Schur.nullity, `Su2Schur.Uniform),
  (`XuGap.Su2Construction.Schur.image_actual, `Su2Schur.Whole),
  (`XuGap.Su2Construction.Schur.chart_coefficients, `Su2Schur.Whole),
  (`XuGap.Su2Construction.proveSchurLaw, `Su2Construction.Schur),
  (`XuGap.Su2Construction.schur_construction, `Su2Construction.Schur),
  (`XuGap.Su2Construction.Quartic.body, `Su2Quartic.Coefficients),
  (`XuGap.Su2Construction.Quartic.second, `Su2Quartic.Coefficients),
  (`XuGap.Su2Construction.Quartic.second_cancel, `Su2Quartic.Coefficients),
  (`XuGap.Su2Construction.Quartic.raw_four, `Su2Quartic.Coefficients),
  (`XuGap.Su2Construction.Quartic.centered_four, `Su2Quartic.Coefficients),
  (`XuGap.Su2Construction.Quartic.unnormalized_four, `Su2Quartic.Coefficients),
  (`XuGap.Su2Construction.Quartic.absent, `Su2Quartic.Coefficients),
  (`XuGap.Su2Construction.Quartic.repeated, `Su2Quartic.Coincidence),
  (`XuGap.Su2Construction.Quartic.covariance_identity, `Su2Quartic.Covariance),
  (`XuGap.Su2Construction.Quartic.quadratic_skew, `Su2Quartic.Cumulant),
  (`XuGap.Su2Construction.Quartic.connected_read, `Su2Quartic.Cumulant),
  (`XuGap.Su2Construction.Quartic.connected_restore, `Su2Quartic.Cumulant),
  (`XuGap.Su2Construction.Quartic.change_massive, `Su2Quartic.Difference),
  (`XuGap.Su2Construction.Quartic.entry_difference, `Su2Quartic.Endpoints),
  (`XuGap.Su2Construction.Quartic.response_difference, `Su2Quartic.Endpoints),
  (`XuGap.Su2Construction.Quartic.response_skew, `Su2Quartic.Entries),
  (`XuGap.Su2Construction.Quartic.polynomial_read, `Su2Quartic.Exterior),
  (`XuGap.Su2Construction.Quartic.fiber_response, `Su2Quartic.FiberChords),
  (`XuGap.Su2Construction.Quartic.any_hybrid, `Su2Quartic.HybridExtension),
  (`XuGap.Su2Construction.Quartic.density_real, `Su2Quartic.Law),
  (`XuGap.Su2Construction.Quartic.density_pos, `Su2Quartic.Law),
  (`XuGap.Su2Construction.Quartic.density_continuous, `Su2Quartic.Law),
  (`XuGap.Su2Construction.Quartic.field_identity, `Su2Quartic.Marginal),
  (`XuGap.Su2Construction.Quartic.marginal, `Su2Quartic.Marginal),
  (`XuGap.Su2Construction.Quartic.fiber_marginal, `Su2Quartic.Marginal),
  (`XuGap.Su2Construction.Quartic.marginal_ratio, `Su2Quartic.Marginal),
  (`XuGap.Su2Construction.Quartic.quadratic_row, `Su2Quartic.MeanBound),
  (`XuGap.Su2Construction.Quartic.covariance_row, `Su2Quartic.PairBound),
  (`XuGap.Su2Construction.Quartic.physical_image, `Su2Quartic.Partition),
  (`XuGap.Su2Construction.Quartic.constant_term, `Su2Quartic.Partition),
  (`XuGap.Su2Construction.Quartic.partition_continuous, `Su2Quartic.Partition),
  (`XuGap.Su2Construction.Quartic.partition_pos, `Su2Quartic.Partition),
  (`XuGap.Su2Construction.Quartic.connected_vertex, `Su2Quartic.Projection),
  (`XuGap.Su2Construction.Quartic.raw_split, `Su2Quartic.Projection),
  (`XuGap.Su2Construction.Quartic.reconstruct, `Su2Quartic.Projection),
  (`XuGap.Su2Construction.Quartic.physical_read, `Su2Quartic.Projection),
  (`XuGap.Su2Construction.Quartic.proveConditionalLaw, `Su2Quartic.Proof),
  (`XuGap.Su2Construction.Quartic.proveConnectedLaw, `Su2Quartic.Proof),
  (`XuGap.Su2Construction.Quartic.provePhysicalLaw, `Su2Quartic.Proof),
  (`XuGap.Su2Construction.Quartic.proveRowLaw, `Su2Quartic.Proof),
  (`XuGap.Su2Construction.Quartic.proveDifferenceLaw, `Su2Quartic.Proof),
  (`XuGap.Su2Construction.Quartic.remove_quadratic, `Su2Quartic.Removal),
  (`XuGap.Su2Construction.Quartic.original_replicas, `Su2Quartic.Replica),
  (`XuGap.Su2Construction.Quartic.mixed_polarity, `Su2Quartic.Sign),
  (`XuGap.Su2Construction.Quartic.solved_color, `Su2Quartic.Solved),
  (`XuGap.Su2Construction.Quartic.piece_separation, `Su2Quartic.Solved),
  (`XuGap.Su2Construction.Quartic.finite_bound, `Su2Quartic.Summation),
  (`XuGap.Su2Construction.Quartic.rooted_of_decay, `Su2Quartic.Summation),
  (`XuGap.Su2Construction.Quartic.rooted_of_point, `Su2Quartic.Trees),
  (`XuGap.Su2Construction.Quartic.rooted_replica, `Su2Quartic.Trees),
  (`XuGap.Su2Construction.proveQuarticLaw, `Su2Construction.Quartic),
  (`XuGap.Su2Construction.quartic_construction, `Su2Construction.Quartic),
  (`XuGap.Su2Construction.Exchange.physical_exponent, `Su2Exchange.AllFields),
  (`XuGap.Su2Construction.Exchange.retainTree_law, `Su2Exchange.AllFields),
  (`XuGap.Su2Construction.Exchange.restore_retainTree, `Su2Exchange.AllFields),
  (`XuGap.Su2Construction.Exchange.raw_measure, `Su2Exchange.AllFields),
  (`XuGap.Su2Construction.Exchange.chart_borel, `Su2Exchange.AllFields),
  (`XuGap.Su2Construction.Exchange.chart_exact, `Su2Exchange.AllFields),
  (`XuGap.Su2Construction.Exchange.retained_chart, `Su2Exchange.AllFields),
  (`XuGap.Su2Construction.Exchange.physical_word_chart, `Su2Exchange.AllFields),
  (`XuGap.Su2Construction.Exchange.shared_parameters, `Su2Exchange.Choices),
  (`XuGap.Su2Construction.Exchange.weighted_fill, `Su2Exchange.Coercive),
  (`XuGap.Su2Construction.Exchange.region_fill, `Su2Exchange.Coercive),
  (`XuGap.Su2Construction.Exchange.admitted_chart, `Su2Exchange.Filling),
  (`XuGap.Su2Construction.Exchange.ad_chord, `Su2Exchange.FixedMean),
  (`XuGap.Su2Construction.Exchange.interior_radius, `Su2Exchange.FixedMean),
  (`XuGap.Su2Construction.Exchange.protected_face, `Su2Exchange.FixedMean),
  (`XuGap.Su2Construction.Exchange.positive_near, `Su2Exchange.FixedMean),
  (`XuGap.Su2Construction.Exchange.admit_ball, `Su2Exchange.FixedMean),
  (`XuGap.Su2Construction.Exchange.exact_mean, `Su2Exchange.FixedMean),
  (`XuGap.Su2Construction.Exchange.all_mean, `Su2Exchange.FixedMean),
  (`XuGap.Su2Construction.Exchange.chart_path, `Su2Exchange.FixedMean),
  (`XuGap.Su2Construction.Exchange.chart_inverse, `Su2Exchange.FixedMean),
  (`XuGap.Su2Construction.Exchange.gauge_criterion, `Su2Exchange.GaugeCriterion),
  (`XuGap.Su2Construction.Exchange.slice_law, `Su2Exchange.GaugeLaw),
  (`XuGap.Su2Construction.Exchange.shell_haar, `Su2Exchange.Guard),
  (`XuGap.Su2Construction.Exchange.chartLink_lip, `Su2Exchange.Guard),
  (`XuGap.Su2Construction.Exchange.physical_box, `Su2Exchange.Guard),
  (`XuGap.Su2Construction.Exchange.peierls, `Su2Exchange.Peierls),
  (`XuGap.Su2Construction.Exchange.proveTreeLaw, `Su2Exchange.Proof),
  (`XuGap.Su2Construction.Exchange.proveGaugeIntegralLaw, `Su2Exchange.Proof),
  (`XuGap.Su2Construction.Exchange.proveNonlinearLaw, `Su2Exchange.Proof),
  (`XuGap.Su2Construction.Exchange.proveReplicaCriterion, `Su2Exchange.Proof),
  (`XuGap.Su2Construction.Exchange.link_error, `Su2Exchange.Quadratic),
  (`XuGap.Su2Construction.Exchange.physical_energy, `Su2Exchange.Quadratic),
  (`XuGap.Su2Construction.Exchange.weighted_lower, `Su2Exchange.Stiffness),
  (`XuGap.Su2Construction.Exchange.stiffness_lower, `Su2Exchange.Stiffness),
  (`XuGap.Su2Construction.Exchange.stiffness_upper, `Su2Exchange.Taylor),
  (`XuGap.Su2Construction.Exchange.exact_error, `Su2Exchange.Taylor),
  (`XuGap.Su2Construction.Exchange.flat_error, `Su2Exchange.Taylor),
  (`XuGap.Su2Construction.proveExchangeLaw, `Su2Construction.Exchange)]
def allowed := [``propext, ``Classical.choice, ``Quot.sound]
def coreTops := [`Init, `Std, `Lean]
def libraryTops := [`Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Plausible, `Cli]
/-- These make the kernel run compiled code. -/
def native := [``Lean.reduceBool, ``Lean.reduceNat]
/-- The kernel computes with literals through these names, so they are replayed first and must come from core. -/
def literals := [``Eq, ``Nat, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.gcd, ``Nat.beq, ``Nat.ble, ``Nat.land,
  ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight, ``Nat.pow, ``Nat.log2, ``String.mk, ``Char.ofNat, ``List.cons]

def refuse {α} (s : String) : IO α := throw <| .userError ("REFUSED " ++ s)

structure Loaded where
  modules : NameSet := {}
  info : Std.HashMap Name ConstantInfo := {}
  origin : Std.HashMap Name Name := {}

/-- Lean itself lets two modules contain the same theorem, for instance an equation lemma made on demand. Nothing else may occur twice. -/
def sameTheorem : ConstantInfo → ConstantInfo → Bool
  | .thmInfo a, .thmInfo b => a.levelParams == b.levelParams && a.type == b.type
  | _, _ => false

/-- Load a module after the modules that its object file imports. -/
partial def load (path : Name → IO FilePath) (m : Name) : StateRefT Loaded IO Unit := do
  if (← get).modules.contains m then return
  modify fun s => { s with modules := s.modules.insert m }
  let (data, _) ← readModuleData (← path m)
  for i in data.imports do load path i.module
  for c in data.constants do
    match (← get).info[c.name]? with
    | none => modify fun s => { s with info := s.info.insert c.name c, origin := s.origin.insert c.name m }
    | some old => unless sameTheorem old c do refuse s!"{c.name} is defined in {(← get).origin[c.name]?} and again in {m}"

/-- Every constant below the roots. -/
def closure (info : Std.HashMap Name ConstantInfo) (roots : List Name) : IO (Std.HashMap Name ConstantInfo) := do
  let mut found : Std.HashMap Name ConstantInfo := {}
  let mut todo := roots.toArray
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if found.contains n then continue
    let some c := info[n]? | refuse s!"constant {n} is missing"
    found := found.insert n c
    todo := todo ++ c.getUsedConstantsAsSet.toArray
    match c with
    | .inductInfo i => todo := todo ++ i.all ++ i.ctors
    | .ctorInfo i => todo := todo.push i.induct
    | .recInfo i => todo := todo ++ i.all
    | _ => pure ()
  return found

/-- The constant that the kernel accepted is the one that was read. -/
def agree : ConstantInfo → ConstantInfo → Bool
  | .axiomInfo a, .axiomInfo b => a == b
  | .defnInfo a, .defnInfo b => a == b
  | .thmInfo a, .thmInfo b => a == b
  | .opaqueInfo a, .opaqueInfo b => a == b
  | .quotInfo a, .quotInfo b => a.name == b.name && a.levelParams == b.levelParams && a.type == b.type
  | .inductInfo a, .inductInfo b => a.name == b.name && a.levelParams == b.levelParams && a.type == b.type
      && a.numParams == b.numParams && a.numIndices == b.numIndices && a.all == b.all && a.ctors == b.ctors
  | .ctorInfo a, .ctorInfo b => a == b
  | .recInfo a, .recInfo b => a == b
  | _, _ => false

def main (args : List String) : IO UInt32 := do
  let stage :: apart :: list :: core :: libraries := args | refuse "wrong arguments"
  let verified := (← IO.FS.lines list).foldl (fun s l => s.insert l.toName) ({} : NameSet)
  let path (m : Name) : IO FilePath := do
    let file (d : String) := modToFilePath d m "olean"
    if statementModules.contains m then return file apart
    if verified.contains m then return file stage
    if coreTops.contains m.getRoot then return file core
    unless libraryTops.contains m.getRoot do refuse s!"module {m} is not in the verified list"
    for d in libraries do if ← (file d).pathExists then return file d
    refuse s!"no object of {m}"
  let ((), s) ← (load path entry).run {}
  let isCore (n : Name) := (s.origin[n]?.map fun m => coreTops.contains m.getRoot).getD false
  -- Only the independent statement and definitions may supply new statement data.
  -- The original regulator and the other upstream modules are hash-pinned.
  for (n, _) in (← closure s.info [statement]).toList do
    let some m := s.origin[n]? | refuse s!"no origin of {n}"
    if (m.getRoot == `Su2Exchange || m.getRoot == `Su2Quartic || m.getRoot == `Su2Schur || m.getRoot == `Su2Network || m.getRoot == `Su2Scalar || m.getRoot == `Su2Weighted || m.getRoot == `Su2Fine || m.getRoot == `Su2Joint || m.getRoot == `Su2Iteration || m.getRoot == `Su2Block || m.getRoot == `Su2Mass || m.getRoot == `Su2Spatial || m.getRoot == `Su2Construction || m.getRoot == `Su2Thermal) && !statementModules.contains m then
      refuse s!"statement depends on proof module {m} through {n}"
  let some root := s.info[statement]? | refuse "no statement"
  unless s.origin[statement]? == some `Su2Construction.ExchangeStatement &&
      (root matches .defnInfo _) && root.levelParams.isEmpty && root.type == mkSort .zero do
    refuse s!"bad statement {statement}"
  unless s.origin[theoremName]? == some entry do refuse "wrong theorem module"
  -- the theorem
  let some thm := s.info[theoremName]? | refuse s!"no {theoremName}"
  unless (thm matches .thmInfo _) && thm.levelParams.isEmpty && thm.type == mkConst statement do
    refuse s!"{theoremName} is not a theorem of type {statement}; its type is {thm.type}"
  let base ← closure s.info literals
  for (n, _) in base.toList do unless isCore n do refuse s!"{n} does not come from core"
  let all ← closure s.info (theoremName :: literals)
  for (n, expected) in suppliers do
    let some c := all[n]? | refuse s!"unused theorem {n}"
    unless (c matches .thmInfo _) && s.origin[n]? == some expected do refuse s!"supplier {n}"
  for n in verified do
    unless s.modules.contains n do refuse s!"unreachable module {n}"
  let mut axioms := #[]
  for (n, c) in all.toList do
    if c.isUnsafe || c.isPartial then refuse s!"unsafe or partial constant {n}"
    if native.contains n then refuse s!"{n} makes the kernel run compiled code"
    if c matches .axiomInfo _ then
      unless allowed.contains n && isCore n do refuse s!"axiom {n}"
      axioms := axioms.push n
  IO.println s!"replay: {(s.modules.toList.filter verified.contains).length} project modules, {s.modules.size} in all; {all.size} constants"
  (← IO.getStdout).flush
  let env ← KReplay.replay base (← mkEmptyEnvironment 0).toKernelEnv
  let env ← KReplay.replay (all.filter fun n _ => !base.contains n) env
  for (n, c) in all.toList do
    unless (env.find? n).any (agree c) do refuse s!"the kernel did not accept {n} as it stands"
  IO.println s!"replay: the kernel accepts {theoremName} : {statement}; axioms {axioms.qsort Name.lt}"
  return 0
