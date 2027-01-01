#!/usr/bin/env python3
"""Replay the charge reduction against pinned assembled article sources.

Run with python3 -I -B verify.py /path/to/project. All 99 upstream source
files in the target's import closure are re-elaborated in a temporary tree.
Two proof scripts in a copy of Paper.TargetTests use explicit matrix
entries to avoid Lean simplifier panics. Paper.Target is unchanged. Only
the pinned Lean distribution and mathlib and its packages are reused.
"""
import argparse
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
INPUT = HERE.parent / "mass_gap_h1_native_point_transfer_20261228"
ARTICLE = "7e958aa62187c293baa94044c5a5abf1d67488c0"
DONOR = "986dd35e0c0c930b90b0cd5886fb066ff7126be0"
MATHLIB = "81a5d257c8e410db227a6665ed08f64fea08e997"
LEAN = "8c9756b28d64dab099da31a4c09229a9e6a2ef35"
TOOLS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
BRIDGE = {"TestSeries": "567c426d9dca0ef1f2c4960c36f9d46b34b0e66b",
          "TestComplete": "fb47e1d6e18669854b96fb4fb5f446ba7204dd76"}
KERNEL = {"Basic": "a0f0de7e3fc4e00eab113b57737efb3e4c886a6b",
          "Jets": "5159f5e7400e622973653a19222f7474215de6cc",
          "Integral": "2b3d2233eaeeb2ef4a13afc3184a037f1a03bc59",
          "Wave": "f56076be31b057549877ac016189e659c6ebe660",
          "Atom": "031a8adfacdee3fcec3cb1de329e776e0ff036dc",
          "Compact": "42a6fab69f5f9281b5f67a21297bebb50e6a9af7",
          "Amb": "951c90fe1beda1090b2565d67bdad7042ccbe769",
          "Points": "965cde8951ee7710cd04aae6e8e712ce81776fc1",
          "Reproduce": "ac23fb7f46616d61b44e44d7b1f3ffa0201c7e1b",
          "Multi": "426d6ef7e41fa985d824f3f107e53df3fd9fea14",
          "Kernel": "4bf1fd7f29a63c3d7ef93a761f1b1df3170438ab"}
KERNEL_INPUT = HERE.parent / "schwartz_kernel_20261230" / "SchwartzKernel"
# fd26954ee2b6e3424c842354ce74dcf548b4fb8f, Renko6626 and Native Astra.
TRANSLATIONS_INPUT = HERE.parent / "overlap_actual_source_20261231" / "translation"
TRANSLATIONS = {
    "FiniteSignedBerezin": "0bcf4cbabdaec37ed29fc10c04ebc7b2d621f3bb",
    "FiniteTargetCorrelation": "d0a33eaa0a2366d920f7976eadb61513149a7a2e",
    "FiniteTargetExpectation": "6f936b4a9f72fd72cecf2c8f37f36a67b60f211e",
    "FiniteTargetMajorana": "a07f1f8dfd79265331e7da953a33aaa80c228a4c",
    "FiniteTargetTranslation": "b51781012826513e97972261b468b7c49bddf4ec",
}
ENTRY = "ChargeLimit.Results"
INPUTS = (
    "ChargeLimit.Physical.WardData",
    "ChargeLimit.Physical.CompactConstruction",
    "ChargeLimit.Physical.TestFamily.CountedConstruction",
    "ChargeLimit.Physical.TestFamily.BatchConstruction",
    "ChargeLimit.Physical.TestFamily.MeanConstruction",
    "ChargeLimit.Physical.PriorConstruction",
    "ChargeLimit.Ordered.ScalarConstruction",
    "ChargeLimit.Ordered.RunningConstruction",
    "ChargeLimit.Ordered.PairEstimates",
    "ChargeLimit.GNS.RankAtMost",
    "ChargeLimit.Ordered.BasicData",
    "ChargeLimit.GNS.SpectralMoments",
    "ChargeLimit.GNS.MomentAxioms",
    "ChargeLimit.Ordered.MomentConstruction",
    "ChargeLimit.Ordered.AggregateLimit",
    "ChargeLimit.Ordered.EuclideanEstimates",
    "ChargeLimit.Ordered.SeparatedSD",
    "ChargeLimit.Ordered.SeparatedConstruction",
    "ChargeLimit.Free.Comparison",
    "ChargeLimit.Free.LatticeComparison",
    "ChargeLimit.Free.LatticeShort",
    "ChargeLimit.Ordered.Regulators.CountedLimit",
    "ChargeLimit.Ordered.CountedSigned",
    "ChargeLimit.Ordered.SampledConstruction",
    "ChargeLimit.Free.ClusterTests",
    "ChargeLimit.Finite.IndexWindow",
    "ChargeLimit.Finite.Protected",
    "ChargeLimit.GNS.AxialFrame",
    "ChargeLimit.GNS.AxialRank",
    "ChargeLimit.Ordered.AxialLimit",
    "ChargeLimit.Ordered.PairWindow",
    "ChargeLimit.Free.PairComparison",
    "ChargeLimit.Ordered.LongPair",
    "ChargeLimit.Ordered.TwoScaleConstruction",
    "ChargeLimit.GNS.AxialSpan",
    "ChargeLimit.Ordered.OnePairConstruction",
    "ChargeLimit.GNS.VacuumBounds",
    "ChargeLimit.GNS.ShearTest",
    "ChargeLimit.GNS.CompactLaw",
    "ChargeLimit.GNS.WordBounds",
    "ChargeLimit.GNS.BoundedLaw",
    "ChargeLimit.GNS.LawTests",
    "ChargeLimit.Ordered.WordIntegrable",
    "ChargeLimit.Ordered.BoundedLimit",
    "ChargeLimit.Ordered.BoundedConstruction",
    "ChargeLimit.Free.BoundedTests",
    "ChargeLimit.Physical.Unseparated",
    "ChargeLimit.Physical.SmoothDomain",
    "ChargeLimit.Vacua.RegularShear",
    "ChargeLimit.GNS.Ward.Tests",
    "ChargeLimit.GNS.Ward.Counted",
    "ChargeLimit.Ordered.WardLimit",
    "ChargeLimit.Physical.LocalEquations",
    "ChargeLimit.Physical.Moment.Aggregate",
    "ChargeLimit.Reconstruction.Envelope",
    "ChargeLimit.Reconstruction.Asymptotic",
    "ChargeLimit.Reconstruction.CountedBounds",
    "ChargeLimit.Reconstruction.Sampled",
    "ChargeLimit.Reconstruction.decoded",
    "ChargeLimit.Reconstruction.Charges",
    "ChargeLimit.Coordinates.Independent",
    "ChargeLimit.Coordinates.IndependentConstruction",
    "ChargeLimit.Coordinates.Grid.FixedPeriods",
    "ChargeLimit.Coordinates.Grid.Bounded",
    "ChargeLimit.Coordinates.Grid.Comparisons",
    "ChargeLimit.Coordinates.Grid.Absolute",
    "ChargeLimit.Reflection.ReflectionPositive",
    "ChargeLimit.GNS.MomentumCuts",
    "ChargeLimit.Reflection.AsymptoticReflection",
    "ChargeLimit.Reconstruction.RowChecks",
    "ChargeLimit.Reconstruction.SchemeChecks",
    "ChargeLimit.Rotation.Angular",
    "ChargeLimit.Rotation.Isotropic",
    "ChargeLimit.Rotation.ChartTests",
    "ChargeLimit.Rotation.SymmetricCharts",
    "ChargeLimit.Reconstruction.EuclideanChecks",
    "ChargeLimit.Reflection.CountedReflection",
    "ChargeLimit.GNS.CountedVacuum",
    "ChargeLimit.Reconstruction.SmallChecks",
    "ChargeLimit.Reconstruction.FiniteRows",
    "ChargeLimit.Reconstruction.RawWard",
    "ChargeLimit.Reconstruction.RawCharts",
    "ChargeLimit.Reconstruction.RawTests",
    "ChargeLimit.Ordered.Panel.FiniteBounds",
    "ChargeLimit.Feasibility.holds",
    "ChargeLimit.Feasibility.Complete",
    "ChargeLimit.Feasibility.Feasible",
    "ChargeLimit.Heat.Bound",
    "ChargeLimit.Heat.Table",
    "ChargeLimit.Heat.Flow",
    "ChargeLimit.Heat.LocalBound",
    "ChargeLimit.Heat.Smeared",
    "ChargeLimit.Heat.Ends",
    "ChargeLimit.Heat.Ends.Fixed",
    "ChargeLimit.Heat.Reads",
    "ChargeLimit.Heat.Reflected",
    "ChargeLimit.Heat.UnitEnd",
    "ChargeLimit.Heat.ProductsBounded",
    "ChargeLimit.Heat.ProductsCauchy",
    "ChargeLimit.Heat.WardLimits",
    "ChargeLimit.Heat.PieceBound",
    "ChargeLimit.Heat.PieceCauchy",
    "ChargeLimit.Heat.AllProducts",
    "ChargeLimit.Heat.ChosenProducts",
    "ChargeLimit.Heat.Charts",
    "ChargeLimit.Heat.CarrierChecks",
    "ChargeLimit.Heat.Forward",
    "ChargeLimit.Heat.Realizes",
    "ChargeLimit.Heat.Words",
    "ChargeLimit.Heat.ScalarBound",
    "ChargeLimit.Heat.Sharp",
    "ChargeLimit.Heat.Reversal",
    "ChargeLimit.Heat.Model",
    "ChargeLimit.Heat.Nondegenerate",
    "ChargeLimit.Heat.Difference",
    "ChargeLimit.Heat.Equations",
    "ChargeLimit.Heat.Matches",
    "ChargeLimit.Heat.Represents",
    "ChargeLimit.Heat.Recovers",
    "ChargeLimit.Heat.Gram",
    "ChargeLimit.Heat.SlowGrowth",
    "ChargeLimit.Heat.StepTest",
    "ChargeLimit.Heat.ShiftLaw",
    "ChargeLimit.Heat.EuclideanWords",
    "ChargeLimit.Heat.VacuumPair",
    "ChargeLimit.Heat.WordInput",
    "ChargeLimit.Heat.GramChecks",
    "ChargeLimit.Heat.Generation",
    "ChargeLimit.Heat.Compatible",
    "ChargeLimit.Heat.Generation.Agrees",
    "ChargeLimit.Heat.WordMap",
    "ChargeLimit.Heat.DiagonalTest",
    "ChargeLimit.Heat.Tangent",
    "ChargeLimit.Heat.FirstOrder",
    "ChargeLimit.Heat.Axes",
    "ChargeLimit.Heat.PauliTest",
    "ChargeLimit.Heat.Flux.Squares",
    "ChargeLimit.Heat.Flux.Reading",
    "ChargeLimit.Heat.Flux.Test",
    "ChargeLimit.Heat.Flux.Action.Single",
    "ChargeLimit.Heat.Flux.Action.Built",
    "ChargeLimit.Heat.Flux.Coordinates",
    "ChargeLimit.Heat.Flux.Patches",
    "ChargeLimit.Selection.LogRate",
    "ChargeLimit.Selection.Box",
    "ChargeLimit.Selection.Matching",
    "ChargeLimit.Selection.Deficit",
    "ChargeLimit.Selection.Sign",
    "ChargeLimit.Selection.Disk.Cap",
    "ChargeLimit.Selection.Disk.Window",
    "ChargeLimit.Selection.Scalar",
    "ChargeLimit.Selection.Trial",
    "ChargeLimit.VacuumSign.Jet",
    "ChargeLimit.VacuumSign.Hankel",
    "ChargeLimit.VacuumSign.Tail",
    "ChargeLimit.VacuumSign.Balance",
    "ChargeLimit.VacuumSign.Window",
    "ChargeLimit.VacuumSign.Local",
    "ChargeLimit.VacuumSign.Growth",
    "ChargeLimit.VacuumSign.Outer",
    "ChargeLimit.VacuumSign.Reading",
    "ChargeLimit.VacuumSign.Shells",
    "ChargeLimit.VacuumSign.Tested",
    "ChargeLimit.VacuumSign.Shape",
    "ChargeLimit.VacuumSign.Inversion",
    "ChargeLimit.VacuumSign.TimeTest",
    "ChargeLimit.VacuumSign.Smeared",
    "ChargeLimit.VacuumSign.Reflection",
    "ChargeLimit.VacuumSign.Regular",
    "ChargeLimit.VacuumSign.Separated",
    "ChargeLimit.VacuumSign.Calibration",
    "ChargeLimit.VacuumSign.Measurements",
    "ChargeLimit.VacuumSign.Measured",
    "ChargeLimit.VacuumSign.Sources",
    "ChargeLimit.VacuumSign.Upper",
    "ChargeLimit.VacuumSign.Resolved",
    "ChargeLimit.Flat.CurrentBound",
    "ChargeLimit.Flat.WordBound",
    "ChargeLimit.Flat.WordKernel",
    "ChargeLimit.Flat.MatrixTest",
    "ChargeLimit.Flat.SideBound",
    "ChargeLimit.Flat.Polarized",
    "ChargeLimit.Flat.Annular",
    "ChargeLimit.Flat.Remote",
    "ChargeLimit.Flat.Band",
    "ChargeLimit.Flat.Average",
    "ChargeLimit.Flat.TwoSided",
    "ChargeLimit.Flat.Oriented",
    "ChargeLimit.Flat.WeakSlab",
    "ChargeLimit.Flat.CurrentSides",
    "ChargeLimit.Flat.Thin",
    "ChargeLimit.Flat.TestedWord",
    "ChargeLimit.Flat.Components",
    "ChargeLimit.Heat.Jets.Motion",
    "ChargeLimit.Heat.Jets.Stable",
    "ChargeLimit.Heat.Jets.Positive",
    "ChargeLimit.Heat.Jets.Dominates",
    "ChargeLimit.Heat.Jets.Bound",
    "ChargeLimit.Heat.Gaps.Derivatives",
    "ChargeLimit.Heat.Gaps.Plane",
    "ChargeLimit.Heat.Gaps.Calculus",
    "ChargeLimit.Heat.Gaps.Preserves",
    "ChargeLimit.Heat.Gaps.Legs.Grading",
    "ChargeLimit.Heat.Gaps.Join",
    "ChargeLimit.Heat.Gaps.Cut",
    "ChargeLimit.Heat.Gaps.System",
    "ChargeLimit.Heat.Gaps.Insert",
    "ChargeLimit.Heat.Gaps.Commute",
    "ChargeLimit.Heat.Gaps.Separate",
    "ChargeLimit.Heat.Gaps.Permutes",
    "ChargeLimit.Heat.Gaps.Turns",
    "ChargeLimit.Heat.Gaps.Slabs",
    "ChargeLimit.Heat.Gaps.Data",
    "ChargeLimit.Heat.Paired",
    "ChargeLimit.Heat.Regularized",
    "ChargeLimit.Heat.Gaps.Expression",
    "ChargeLimit.Heat.Gaps.NoChiralFlux",
    "ChargeLimit.Heat.Gaps.ThreeRays",
    "ChargeLimit.Heat.Gaps.SpinTurn",
    "ChargeLimit.Heat.Gaps.Ray",
    "ChargeLimit.Heat.Gaps.FiniteCost",
    "ChargeLimit.Heat.Bridge.Compare",
    "ChargeLimit.Heat.Bridge.SingleFlux",
    "ChargeLimit.Heat.Bridge.First",
    "ChargeLimit.Heat.Bridge.Checks",
    "ChargeLimit.Heat.Bridge.Total",
    "ChargeLimit.Heat.Bridge.ListTest",
    "ChargeLimit.Heat.Bridge.SpinList",
    "ChargeLimit.Heat.Bridge.Counted",
    "ChargeLimit.Heat.Period.CompactTest",
    "ChargeLimit.Heat.Period.GramTest",
    "ChargeLimit.Heat.Period.Symmetry",
    "ChargeLimit.Heat.Period.ShiftTest",
    "ChargeLimit.Heat.Period.SlopeTest",
    "ChargeLimit.Heat.Period.CalculusTest",
    "ChargeLimit.Heat.Period.JoinTest",
    "ChargeLimit.Heat.Period.CutTest",
    "ChargeLimit.Heat.Period.Mixed",
    "ChargeLimit.Heat.Period.BandTest",
    "ChargeLimit.Heat.Period.SampleTest",
    "ChargeLimit.Heat.Period.Bounds",
    "ChargeLimit.Heat.Period.Tests",
    "ChargeLimit.Heat.Period.MeasuredTests",
    "ChargeLimit.Heat.Period.Supply",
    "ChargeLimit.Heat.Mesh.Tight",
    "ChargeLimit.Heat.Mesh.Probes",
    "ChargeLimit.Heat.Mesh.Compared",
    "ChargeLimit.Heat.Mesh.Wick",
    "ChargeLimit.Heat.Mesh.Short",
    "ChargeLimit.Heat.Mesh.Signed",
    "ChargeLimit.Heat.Assembly.Spin",
    "ChargeLimit.Heat.Assembly.Matrices",
    "ChargeLimit.Heat.Assembly.Checks",
    "ChargeLimit.Heat.Assembly.Fit",
    "ChargeLimit.Heat.Assembly.Inputs",
    "ChargeLimit.Heat.Assembly.TrialChecks",
    "ChargeLimit.Contact.Rule",
    "ChargeLimit.Contact.Protected",
    "ChargeLimit.Cubes.Scaling",
    "ChargeLimit.Contact.Channel",
    "ChargeLimit.Cubes.Controls",
    "ChargeLimit.Cubes.Tail",
    "ChargeLimit.Contact.Exact",
    "ChargeLimit.Contact.Moderate",
    "ChargeLimit.Haar.Chart",
    "ChargeLimit.Haar.Exposed",
    "ChargeLimit.Plaquette.Same",
    "ChargeLimit.Plaquette.Chiral",
    "ChargeLimit.Plaquette.Sector",
    "ChargeLimit.Plaquette.polynomial",
    "ChargeLimit.Plaquette.Achieves",
    "ChargeLimit.Minor.Tested",
    "ChargeLimit.Minor.Cover",
    "ChargeLimit.MassBound.weight",
    "ChargeLimit.MassBound.offer",
    "ChargeLimit.MassBound.estimate",
    "ChargeLimit.MassBound.HasWindow",
    "ChargeLimit.MassBound.Controlled",
    "ChargeLimit.Ultraviolet.Detected",
    "ChargeLimit.Ultraviolet.Large",
    "ChargeLimit.Sector.Homogeneous",
    "ChargeLimit.Sector.source",
    "ChargeLimit.Sector.measured",
    "ChargeLimit.Sector.Samples",
    "ChargeLimit.Sector.observed",
    "ChargeLimit.Sector.ShortSamples",
    "ChargeLimit.Sector.Implements",
    "ChargeLimit.Sector.Stable",
    "ChargeLimit.Sector.Respects",
    "ChargeLimit.LatticeWard.Admissible",
    "ChargeLimit.LatticeWard.remainder",
    "ChargeLimit.LatticeWard.contact",
    "ChargeLimit.LatticeWard.failure",
    "ChargeLimit.LatticeWard.Approaches",
    "ChargeLimit.LatticeWard.divergenceTest",
    "ChargeLimit.LatticeWard.ConvergesAt",
    "ChargeLimit.LatticeWard.BoundedAt",
    "ChargeLimit.LatticeWard.Conserves",
    "ChargeLimit.LatticeWard.square",
    "ChargeLimit.LatticeWard.wickRows",
    "ChargeLimit.LatticeWard.Vanishes",
    "ChargeLimit.LatticeWard.TwoPoint",
    "ChargeLimit.LatticeWard.mixed",
    "ChargeLimit.LatticeWard.score",
    "ChargeLimit.LatticeWard.readAt",
    "ChargeLimit.LatticeWard.Silent",
    "ChargeLimit.LatticeWard.Small",
    "ChargeLimit.LatticeWard.signal",
    "ChargeLimit.LatticeWard.Recurrent",
    "ChargeLimit.LatticeWard.OnVacuum",
    "ChargeLimit.LatticeWard.OnWords",
    "ChargeLimit.LatticeWard.EmptyTests",
    "ChargeLimit.LatticeWard.BilinearTest",
    "ChargeLimit.LatticeWard.Quiet",
    "ChargeLimit.Heat.Assembly.Microscopic",
    "ChargeLimit.Heat.Assembly.MicroFit",
    "ChargeLimit.Heat.Assembly.MicroTrials",
    "ChargeLimit.LatticeWard.atSlot",
    "ChargeLimit.LatticeWard.Restored",
    "ChargeLimit.LatticeWard.signedRow",
    "ChargeLimit.LatticeWard.failureAt",
    "ChargeLimit.LatticeWard.sequenceAt",
    "ChargeLimit.LatticeWard.divergenceAt",
    "ChargeLimit.LatticeWard.Compared",
    "ChargeLimit.LatticeWard.AuxSmall",
    "ChargeLimit.LatticeWard.ComparePairs",
    "ChargeLimit.Clover.Aligned",
    "ChargeLimit.Clover.Check",
    "ChargeLimit.Clover.Columns",
    "ChargeLimit.Heat.Assembly.CloverCurve",
    "ChargeLimit.Heat.Assembly.CloverFit",
    "ChargeLimit.Heat.Assembly.CloverTrials",
    "ChargeLimit.Cube.Calibration",
    "ChargeLimit.Born.Witness",
    "ChargeLimit.Born.Within",
    "ChargeLimit.Born.Matched",
    "ChargeLimit.Born.UV",
    "ChargeLimit.Born.Columns",
    "ChargeLimit.Born.fitted",
    "ChargeLimit.Born.tune",
    "ChargeLimit.Born.weight2",
    "ChargeLimit.Born.energy2",
    "ChargeLimit.Born.current3",
    "ChargeLimit.Born.magnitude",
    "ChargeLimit.Born.leading",
    "ChargeLimit.Born.FixedTest",
    "ChargeLimit.Intrinsic.Slot.read",
    "ChargeLimit.Intrinsic.SilentPairs",
    "ChargeLimit.Intrinsic.Active",
    "ChargeLimit.Intrinsic.slope",
    "ChargeLimit.Intrinsic.sample",
    "ChargeLimit.Intrinsic.Six.good",
    "ChargeLimit.Intrinsic.Six.det",
    "ChargeLimit.Intrinsic.Six.w",
    "ChargeLimit.Intrinsic.Six.z",
    "ChargeLimit.Intrinsic.Six.y",
    "ChargeLimit.Intrinsic.selected",
    "ChargeLimit.Intrinsic.canonical",
    "ChargeLimit.Intrinsic.FixedLimit",
    "ChargeLimit.Intrinsic.WordTests",
    "ChargeLimit.Intrinsic.WordConstruction",
    "ChargeLimit.Intrinsic.Normalized",
    "ChargeLimit.Intrinsic.Construction",
    "ChargeLimit.Intrinsic.combine",
    "ChargeLimit.Intrinsic.weights",
    "ChargeLimit.Intrinsic.finiteSix",
    "ChargeLimit.Intrinsic.pool",
    "ChargeLimit.Intrinsic.estimator",
    "ChargeLimit.Intrinsic.Numerical",
    "ChargeLimit.Intrinsic.SamePatch",
    "ChargeLimit.FreeGram.Near",
    "ChargeLimit.FreeGram.smear",
    "ChargeLimit.FreeGram.bare",
    "ChargeLimit.FreeGram.observed",
    "ChargeLimit.FreeGram.table",
    "ChargeLimit.FreeGram.unnormalized",
    "ChargeLimit.FreeGram.Flow.measured",
    "ChargeLimit.FreeGram.Flow",
    "ChargeLimit.FreeGram.Control",
    "ChargeLimit.FreeGram.Columns",
    "ChargeLimit.FreeGram.Split",
    "ChargeLimit.FreeGram.Sources",
    "ChargeLimit.FreeGram.Separated",
    "ChargeLimit.FreeGram.Entries",
    "ChargeLimit.FreeGram.Matched",
    "ChargeLimit.FreeGram.Growth",
    "ChargeLimit.FreeGram.Decay",
    "ChargeLimit.Channel.Lowest",
    "ChargeLimit.Channel.Weak",
    "ChargeLimit.Channel.Equivalent",
    "ChargeLimit.Channel.Cubic",
    "ChargeLimit.Channel.Color.Admissible",
    "ChargeLimit.Channel.Color.Invariant₁",
    "ChargeLimit.Channel.Color.Invariant₂",
    "ChargeLimit.Channel.Color.Invariant₃",
    "ChargeLimit.Channel.Agrees",
    "ChargeLimit.Channel.HasReadings",
    "ChargeLimit.Channel.Compatible",
    "ChargeLimit.Transport.Near",
    "ChargeLimit.Transport.Frame",
    "ChargeLimit.Transport.Step",
    "ChargeLimit.Transport.Estimates",
    "ChargeLimit.Transport.Priced",
    "ChargeLimit.Transport.Raw",
    "ChargeLimit.Transport.Run.Valid",
    "ChargeLimit.Transport.Schedule",
    "ChargeLimit.Transport.Current",
    "ChargeLimit.Transport.Budget.Covers",
    "ChargeLimit.Transport.Expanded",
    "ChargeLimit.Transport.Children",
    "ChargeLimit.Mixing.Passes",
    "ChargeLimit.Mixing.Minors",
    "ChargeLimit.Mixing.PairTest",
    "ChargeLimit.Mixing.RelativeSmall",
    "ChargeLimit.Mixing.Checks",
    "ChargeLimit.Mixing.Together",
    "ChargeLimit.Mixing.Valid",
    "ChargeLimit.Mixing.Pairs",
    "ChargeLimit.Mixing.Determinants",
    "ChargeLimit.Screen.Surface",
    "ChargeLimit.Screen.TwoStage",
    "ChargeLimit.Screen.panel",
    "ChargeLimit.Screen.reading",
    "ChargeLimit.Screen.value",
    "ChargeLimit.Screen.Pass",
    "ChargeLimit.Screen.cost",
    "ChargeLimit.Screen.Point",
    "ChargeLimit.Screen.Construction",
    "ChargeLimit.OneField.Samples",
    "ChargeLimit.OneField.Prior",
    "ChargeLimit.OneField.Checks",
    "ChargeLimit.OneField.Construction",
    "ChargeLimit.OneField.Inequalities",
    "ChargeLimit.OneField.Balance",
    "ChargeLimit.OneField.Algebra",
    "ChargeLimit.OneField.Flat",
    "ChargeLimit.OneField.ScalarConstruction",
    "ChargeLimit.OneField.read",
    "ChargeLimit.OneField.Satisfiable",
    "ChargeLimit.OneField.Approx",
    "ChargeLimit.OneField.Batch",
    "ChargeLimit.OneField.Batches",
    "ChargeLimit.OneField.BatchConstruction",
    "ChargeLimit.OneField.Search",
    "ChargeLimit.OneField.Screened",
    "ChargeLimit.Stability.Port.probe",
    "ChargeLimit.Stability.Port.Signal",
    "ChargeLimit.Stability.Port.Solves",
    "ChargeLimit.Stability.Port.Bound",
    "ChargeLimit.Stability.Port.Trials",
    "ChargeLimit.Stability.Four",
    "ChargeLimit.Stability.Sector",
    "ChargeLimit.Stability.Construction",
    "ChargeLimit.Stability.Pass",
    "ChargeLimit.Stability.Port.Accuracy",
    "ChargeLimit.Stability.Port.condition",
    "ChargeLimit.Stability.Port.budget",
    "ChargeLimit.Stability.Port.Guard",
    "ChargeLimit.Stability.Measured",
    "ChargeLimit.Equation.linkRow",
    "ChargeLimit.Equation.spinRow",
    "ChargeLimit.Equation.Test",
    "ChargeLimit.Equation.Small",
    "ChargeLimit.Push.W",
    "ChargeLimit.Push.D",
    "ChargeLimit.Push.P",
    "ChargeLimit.Push.breaking",
    "ChargeLimit.Push.Estimate",
    "ChargeLimit.Force.Collar",
    "ChargeLimit.Force.Window",
    "ChargeLimit.Force.envelope",
    "ChargeLimit.Force.force",
    "ChargeLimit.Force.mild",
    "ChargeLimit.Force.hard",
    "ChargeLimit.Force.threshold",
    "ChargeLimit.Force.upper",
    "ChargeLimit.Force.budget",
    "ChargeLimit.Force.shift",
    "ChargeLimit.Force.second",
    "ChargeLimit.Center.convertRaw",
    "ChargeLimit.Center.ext",
    "ChargeLimit.Center.delta",
    "ChargeLimit.Center.cubic",
    "ChargeLimit.Center.external",
    "ChargeLimit.Center.link",
    "ChargeLimit.Center.linkCross",
    "ChargeLimit.Center.spin",
    "ChargeLimit.Center.spinCross",
    "ChargeLimit.Center.part",
    "ChargeLimit.Center.read",
    "ChargeLimit.Center.Admitted",
    "ChargeLimit.Center.Balance",
    "ChargeLimit.Tail.rate",
    "ChargeLimit.Tail.near",
    "ChargeLimit.Tail.cost",
    "ChargeLimit.Tail.leg",
    "ChargeLimit.Tail.ray",
    "ChargeLimit.Tail.total",
    "ChargeLimit.Tail.ordinaryCost",
    "ChargeLimit.Tail.derivativeCost",
    "ChargeLimit.Tail.depth",
    "ChargeLimit.Cross.Jet",
    "ChargeLimit.Cross.reduction",
    "ChargeLimit.Cross.Far",
    "ChargeLimit.Cross.Small",
    "ChargeLimit.Cross.linkCost",
    "ChargeLimit.Cross.spinCost",
    "ChargeLimit.Cross.loss",
    "ChargeLimit.ScalarMass.Positive",
    "ChargeLimit.ScalarMass.Balanced",
    "ChargeLimit.ScalarMass.source",
    "ChargeLimit.ScalarMass.moment",
    "ChargeLimit.ScalarMass.Priced",
    "ChargeLimit.ScalarMass.mean",
    "ChargeLimit.ScalarMass.cost",
    "ChargeLimit.Separated.Permitted",
    "ChargeLimit.Separated.response",
    "ChargeLimit.Separated.SpaceGap",
    "ChargeLimit.Separated.Slow",
    "ChargeLimit.Separated.Moments",
    "ChargeLimit.Separated.Letters",
    "ChargeLimit.Separated.Allowed",
    "ChargeLimit.Separated.price",
    "ChargeLimit.Separated.series",
    "ChargeLimit.Separated.Local",
    "ChargeLimit.Separated.breaking",
    "ChargeLimit.Separated.centered",
    "ChargeLimit.Separated.Scales",
    "ChargeLimit.Separated.Probes",
    "ChargeLimit.Separated.Permit",
    "ChargeLimit.Separated.Test",
    "ChargeLimit.Susceptibility.wickPower",
    "ChargeLimit.Susceptibility.state",
    "ChargeLimit.Susceptibility.Window",
    "ChargeLimit.Susceptibility.Bound",
    "ChargeLimit.Susceptibility.Volume",
    "ChargeLimit.Susceptibility.EvenBounds",
    "ChargeLimit.Susceptibility.susceptibility",
    "ChargeLimit.Susceptibility.Test",
    "ChargeLimit.Neutral.half",
    "ChargeLimit.Neutral.literal",
    "ChargeLimit.Neutral.kept",
    "ChargeLimit.Neutral.weight",
    "ChargeLimit.Neutral.coefficient",
    "ChargeLimit.Neutral.reading",
    "ChargeLimit.Neutral.cost",
    "ChargeLimit.Neutral.Opposite",
    "ChargeLimit.Neutral.Retained",
    "ChargeLimit.Neutral.expense",
    "ChargeLimit.Neutral.share",
    "ChargeLimit.Neutral.Joint",
    "ChargeLimit.Neutral.Relative",
    "ChargeLimit.Curvature.rate",
    "ChargeLimit.Curvature.modes",
    "ChargeLimit.Curvature.profile",
    "ChargeLimit.Curvature.response",
    "ChargeLimit.Curvature.full",
    "ChargeLimit.Curvature.cost",
    "ChargeLimit.Whitney.down",
    "ChargeLimit.Whitney.up",
    "ChargeLimit.Whitney.curl",
    "ChargeLimit.Whitney.spread",
    "ChargeLimit.Whitney.action",
    "ChargeLimit.Whitney.vertical",
    "ChargeLimit.Whitney.minimizing",
    "ChargeLimit.Whitney.schur",
    "ChargeLimit.Whitney.defect",
    "ChargeLimit.Whitney.slope",
    "ChargeLimit.Whitney.lap",
    "ChargeLimit.Whitney.lapEdges",
    "ChargeLimit.Whitney.kernel",
    "ChargeLimit.Whitney.induced",
    "ChargeLimit.Whitney.remainder",
    "ChargeLimit.Adapter.physical",
    "ChargeLimit.Adapter.schedule",
    "ChargeLimit.Adapter.correction",
    "ChargeLimit.Adapter.ward",
    "ChargeLimit.Adapter.literal",
    "ChargeLimit.Tree.Tangent",
    "ChargeLimit.Tree.Feasible",
    "ChargeLimit.Tree.HasCost",
    "ChargeLimit.Tree.HasRate",
    "ChargeLimit.Tree.factor",
    "ChargeLimit.Tree.Aligned",
    "ChargeLimit.Tree.effective",
    "ChargeLimit.Tree.measured",
    "ChargeLimit.Tree.forward",
    "ChargeLimit.Tree.currentTerm",
    "ChargeLimit.Tree.discrepancy",
    "ChargeLimit.Tree.forwardError",
    "ChargeLimit.Whitney.centered",
    "ChargeLimit.Whitney.readClover",
    "ChargeLimit.Tree.pairing",
    "ChargeLimit.Tree.inducedForce",
    "ChargeLimit.Tree.stencil",
    "ChargeLimit.Tree.forceReading",
    "ChargeLimit.Tree.response",
    "ChargeLimit.Tree.symbol",
    "ChargeLimit.Tree.stripeField",
    "ChargeLimit.Dispersion.Anti",
    "ChargeLimit.Dispersion.Joint",
    "ChargeLimit.Dispersion.radius",
    "ChargeLimit.Dispersion.symbol",
    "ChargeLimit.Dispersion.wave",
    "ChargeLimit.Dispersion.phase",
    "ChargeLimit.Dispersion.angle",
    "ChargeLimit.Dispersion.observed",
    "ChargeLimit.Dispersion.probe",
    "ChargeLimit.Dispersion.test",
    "ChargeLimit.Dispersion.record",
    "ChargeLimit.Dispersion.reading",
    "ChargeLimit.Dispersion.output",
    "ChargeLimit.Dispersion.projected",
    "ChargeLimit.Forest.Branch",
    "ChargeLimit.Forest.Anchored",
    "ChargeLimit.Forest.Fixed",
    "ChargeLimit.Forest.lift",
    "ChargeLimit.Forest.reduce",
    "ChargeLimit.Forest.reference",
    "ChargeLimit.Forest.distanceSq",
    "ChargeLimit.Forest.curvatureSq",
    "ChargeLimit.Forest.linkSq",
    "ChargeLimit.Forest.TreeFixed",
    "ChargeLimit.Forest.Based",
    "ChargeLimit.Forest.sectionMap",
    "ChargeLimit.Forest.Slice",
    "ChargeLimit.Forest.optimum",
    "ChargeLimit.Optimum.Slope",
    "ChargeLimit.Optimum.Velocity",
    "ChargeLimit.Optimum.Rooted",
    "ChargeLimit.Optimum.Trial",
    "ChargeLimit.Optimum.Minimizes",
    "ChargeLimit.Optimum.Maximizes",
    "ChargeLimit.Optimum.minimum",
    "ChargeLimit.Optimum.maximum",
    "ChargeLimit.Optimum.Large",
    "ChargeLimit.Optimum.profile",
    "ChargeLimit.Optimum.rooted",
    "ChargeLimit.Optimum.stripe",
    "ChargeLimit.TreeHaar.branch",
    "ChargeLimit.TreeHaar.reserved",
    "ChargeLimit.TreeHaar.slot",
    "ChargeLimit.TreeHaar.read",
    "ChargeLimit.TreeHaar.fill",
    "ChargeLimit.TreeHaar.extend",
    "ChargeLimit.TreeHaar.frame",
    "ChargeLimit.TreeHaar.undo",
    "ChargeLimit.TreeHaar.encode",
    "ChargeLimit.TreeHaar.decode",
    "ChargeLimit.TreeHaar.coordinates",
    "ChargeLimit.TreeHaar.rebuild",
    "ChargeLimit.TreeHaar.Invariant",
    "ChargeLimit.TreeHaar.density",
    "ChargeLimit.TreeHaar.functional",
    "ChargeLimit.TreeHaar.cell",
    "ChargeLimit.TreeHaar.act",
    "ChargeLimit.Laplace.point",
    "ChargeLimit.Laplace.cap",
    "ChargeLimit.Laplace.dim",
    "ChargeLimit.Laplace.volumeAt",
    "ChargeLimit.Laplace.action",
    "ChargeLimit.Laplace.heat",
    "ChargeLimit.Laplace.bulk",
    "ChargeLimit.Laplace.prefactor",
    "ChargeLimit.Laplace.integrand",
    "ChargeLimit.Laplace.partition",
    "ChargeLimit.Laplace.mean",
    "ChargeLimit.Laplace.power",
    "ChargeLimit.Laplace.Vanishes",
    "ChargeLimit.Laplace.average",
    "ChargeLimit.Laplace.Available",
    "ChargeLimit.Laplace.levels",
    "ChargeLimit.Laplace.bottom",
    "ChargeLimit.Laplace.free",
    "ChargeLimit.Laplace.rate",
    "ChargeLimit.Thermal.both",
    "ChargeLimit.Thermal.punctured",
    "ChargeLimit.Thermal.Joint",
    "ChargeLimit.Thermal.half",
    "ChargeLimit.Thermal.Phase",
    "ChargeLimit.Thermal.Phase.change",
    "ChargeLimit.Thermal.Expansion",
    "ChargeLimit.Thermal.Expansion.relative",
    "ChargeLimit.Thermal.Expansion.Represents",
    "ChargeLimit.Thermal.Taylor.first",
    "ChargeLimit.Thermal.Taylor.second",
    "ChargeLimit.Thermal.Taylor.rem",
    "ChargeLimit.Thermal.ratioLog",
    "ChargeLimit.Thermal.ratioExp",
    "ChargeLimit.Thermal.Expansion.slope",
    "ChargeLimit.Thermal.Expansion.correction",
    "ChargeLimit.Thermal.Expansion.coefficient",
    "ChargeLimit.Thermal.Model.shift",
    "ChargeLimit.Thermal.Model.path",
    "ChargeLimit.Thermal.Model.Smooth",
    "ChargeLimit.Thermal.Model.matrices",
    "ChargeLimit.Thermal.Model.field",
    "ChargeLimit.Thermal.Model.deform",
    "ChargeLimit.Thermal.Model.energy",
    "ChargeLimit.Thermal.Model.cutoff",
    "ChargeLimit.Thermal.Model.phase",
    "ChargeLimit.Thermal.Model.expansion",
    "ChargeLimit.Thermal.Model.coefficient",
    "ChargeLimit.Thermal.Model.responds",
    "ChargeLimit.Thermal.Model.spin_row",
    "ChargeLimit.Thermal.Model.bulkMark",
    "ChargeLimit.Thermal.Model.edgeMark",
    "ChargeLimit.Thermal.Model.average",
    "ChargeLimit.Thermal.Model.averageC",
    "ChargeLimit.Thermal.Model.Reads",
    "ChargeLimit.Thermal.Model.equations",
    "ChargeLimit.Thermal.Model.sign_test",
    "ChargeLimit.Thermal.Model.estimates",
    "ChargeLimit.Thermal.Model.fitted",
    "ChargeLimit.Thermal.Projection.output",
    "ChargeLimit.Thermal.Projection.equations",
    "ChargeLimit.Thermal.Signed.vacuum",
    "ChargeLimit.Thermal.Signed.test",
    "ChargeLimit.Thermal.Signed.partitionC",
    "ChargeLimit.Thermal.Signed.ratio",
    "ChargeLimit.Thermal.Signed.equations",
    "ChargeLimit.Thermal.Signed.fitted",
    "ChargeLimit.Thermal.Signed.projected",
    "ChargeLimit.Thermal.Signed.sign_test",
    "ChargeLimit.Thermal.Signed.density",
    "ChargeLimit.Thermal.Signed.observable",
    "ChargeLimit.Thermal.Signed.expectation_eq",
    "ChargeLimit.Thermal.Vacuum.potential",
    "ChargeLimit.Thermal.Vacuum.logPf",
    "ChargeLimit.Thermal.Vacuum.secant",
    "ChargeLimit.Thermal.Vacuum.curvature",
    "ChargeLimit.Thermal.Vacuum.cost",
    "ChargeLimit.Thermal.Vacuum.coefficient",
    "ChargeLimit.Thermal.Vacuum.agree",
    "ChargeLimit.Chart.action",
    "ChargeLimit.Chart.field",
    "ChargeLimit.Chart.Free",
    "ChargeLimit.Chart.grad",
    "ChargeLimit.Chart.Fiber",
    "ChargeLimit.Chart.diag",
    "ChargeLimit.Chart.uniform",
    "ChargeLimit.Chart.Near",
    "ChargeLimit.Chart.seed",
    "ChargeLimit.Chart.Bounds.ratio",
    "ChargeLimit.Chart.Bounds.margin",
    "ChargeLimit.Chart.Bounds.solve",
    "ChargeLimit.Chart.Bounds.lift",
    "ChargeLimit.Chart.stationary_section",
    "ChargeLimit.Chart.block",
    "ChargeLimit.Chart.Bounds.green",
    "ChargeLimit.Chart.Bounds.response",
    "ChargeLimit.Chart.farRow",
    "ChargeLimit.Chart.Bounds.tangent",
    "ChargeLimit.Chart.Bounds.equations",
    "ChargeLimit.Chart.Bounds.value",
    "ChargeLimit.Chart.Bounds.reduced",
    "ChargeLimit.Chart.Bounds.coarseRow",
    "ChargeLimit.Chart.Bounds.locality",
    "ChargeLimit.Chart.Coordinates.ambient",
    "ChargeLimit.Chart.Coordinates.log",
    "ChargeLimit.Chart.Coordinates.data",
    "ChargeLimit.Chart.Coordinates.distance",
    "ChargeLimit.Chart.Coordinates.Control.point",
    "ChargeLimit.Chart.Coordinates.Control.radius",
    "ChargeLimit.Chart.Coordinates.Control.constant",
    "ChargeLimit.Chart.Coordinates.global_extrema",
    "ChargeLimit.Gibbs.weight",
    "ChargeLimit.Gibbs.peak",
    "ChargeLimit.Gibbs.distSq",
    "ChargeLimit.Gibbs.mass",
    "ChargeLimit.Gibbs.tilt",
    "ChargeLimit.Gibbs.event",
    "ChargeLimit.Gibbs.probability",
    "ChargeLimit.Gibbs.Estimate",
    "ChargeLimit.Gibbs.Common",
    "ChargeLimit.Gibbs.concentration",
    "ChargeLimit.Chart.Bounds.slope",
    "ChargeLimit.Chart.Coordinates.Control.Zone.charge",
    "ChargeLimit.Gibbs.classical_bound",
    "ChargeLimit.Gibbs.classical_limit",
    "ChargeLimit.Chart.Bounds.Modulus",
    "ChargeLimit.Chart.Bounds.amplitude",
    "ChargeLimit.Chart.Bounds.cubic",
    "ChargeLimit.Chart.Coordinates.vector",
    "ChargeLimit.Gibbs.schur_estimate",
    "ChargeLimit.Gibbs.relative",
    "ChargeLimit.Gibbs.varying",
    "ChargeLimit.Gibbs.Volume.sectionAt",
    "ChargeLimit.Gibbs.Volume.cubic_mass",
    "ChargeLimit.Gibbs.entropy",
    "ChargeLimit.Gibbs.entropy_limit",
    "ChargeLimit.LocalHaar.put",
    "ChargeLimit.LocalHaar.get",
    "ChargeLimit.LocalHaar.shift",
    "ChargeLimit.LocalHaar.jac",
    "ChargeLimit.LocalHaar.Regular",
    "ChargeLimit.LocalHaar.Regular.Core",
    "ChargeLimit.LocalHaar.Regular.Core.density",
    "ChargeLimit.LocalHaar.coordinate_law",
    "ChargeLimit.Asymptotic.size",
    "ChargeLimit.Asymptotic.cost",
    "ChargeLimit.Asymptotic.form",
    "ChargeLimit.Asymptotic.Phase",
    "ChargeLimit.Asymptotic.Window",
    "ChargeLimit.Asymptotic.normal",
    "ChargeLimit.Asymptotic.gaussianMass",
    "ChargeLimit.Asymptotic.damped",
    "ChargeLimit.Asymptotic.prefactor",
    "ChargeLimit.Fluctuation.center",
    "ChargeLimit.Fluctuation.energy",
    "ChargeLimit.Fluctuation.amplitude",
    "ChargeLimit.Fluctuation.coefficient",
    "ChargeLimit.Fluctuation.scaled",
    "ChargeLimit.Fluctuation.correction",
    "ChargeLimit.Fluctuation.pf",
    "ChargeLimit.Fluctuation.marked",
    "ChargeLimit.Fluctuation.signedCorrection",
    "ChargeLimit.Fluctuation.integrated",
    "ChargeLimit.Fluctuation.massless",
    "ChargeLimit.Asymptotic.Gaussian.basis",
    "ChargeLimit.Asymptotic.Gaussian.bilinear",
    "ChargeLimit.Asymptotic.Gaussian.matrix",
    "ChargeLimit.Asymptotic.Gaussian.determinant",
    "ChargeLimit.Asymptotic.Gaussian.evaluate",
    "ChargeLimit.Fluctuation.gaugeLoop",
    "ChargeLimit.Fluctuation.signedLoop",
    "ChargeLimit.Fluctuation.loops",
    "ChargeLimit.ThermalJet.Regular",
    "ChargeLimit.ThermalJet.Moving",
    "ChargeLimit.ThermalJet.partition",
    "ChargeLimit.ThermalJet.Expansion",
    "ChargeLimit.ThermalJet.Moving.expansion",
    "ChargeLimit.ThermalJet.changeLog",
    "ChargeLimit.ThermalJet.Expansion.logs",
    "ChargeLimit.Fluctuation.SmoothPath",
    "ChargeLimit.Fluctuation.shift",
    "ChargeLimit.Fluctuation.rateShift",
    "ChargeLimit.Fluctuation.loopSecant",
    "ChargeLimit.Fluctuation.signedShift",
    "ChargeLimit.Fluctuation.signedRateShift",
    "ChargeLimit.Fluctuation.signedSecant",
    "ChargeLimit.Fluctuation.SecondOrder",
    "ChargeLimit.Fluctuation.second_order",
    "ChargeLimit.Fluctuation.rays",
    "ChargeLimit.LogDet.speed",
    "ChargeLimit.LogDet.secondTrace",
    "ChargeLimit.LogDet.jacobi",
    "ChargeLimit.Fluctuation.traceTerm",
    "ChargeLimit.Fluctuation.response",
    "ChargeLimit.Fluctuation.formula",
    "ChargeLimit.Fluctuation.explicit_rays",
    "ChargeLimit.Fluctuation.shell",
    "ChargeLimit.Fluctuation.localShift",
    "ChargeLimit.Fluctuation.intrinsic_shift",
    "ChargeLimit.Fluctuation.split_response",
    "ChargeLimit.Fluctuation.shell_response",
    "ChargeLimit.Fluctuation.compare_cutoffs",
    "ChargeLimit.Fluctuation.gaugePotential",
    "ChargeLimit.Fluctuation.signedPotential",
    "ChargeLimit.Fluctuation.gaugeForm",
    "ChargeLimit.Fluctuation.signedForm",
    "ChargeLimit.Fluctuation.tangent_secants",
    "ChargeLimit.Fluctuation.insensitive",
    "ChargeLimit.Fluctuation.gradient",
    "ChargeLimit.Fluctuation.divergence",
    "ChargeLimit.Fluctuation.gauge_identity",
    "ChargeLimit.Fluctuation.gradients",
    "ChargeLimit.Fluctuation.transverse",
    "ChargeLimit.FreeHessian.idx",
    "ChargeLimit.FreeHessian.H",
    "ChargeLimit.FreeHessian.inverse",
    "ChargeLimit.FreeHessian.entries",
    "ChargeLimit.FreeHessian.decay",
    "ChargeLimit.FreeHessian.shifted",
    "ChargeLimit.FreeHessian.panel",
    "ChargeLimit.FreeHessian.potential",
    "ChargeLimit.FreeHessian.ray",
    "ChargeLimit.FreeHessian.stationary",
    "ChargeLimit.FreeHessian.reduction",
    "ChargeLimit.FreeHessian.gauge_bound",
    "ChargeLimit.FreeHessian.inverse_ball",
    "ChargeLimit.FreeHessian.fine_bound",
    "ChargeLimit.FreeHessian.log_cubic",
    "ChargeLimit.FreeHessian.quad",
    "ChargeLimit.FreeHessian.jointCost",
    "ChargeLimit.FreeHessian.branch",
    "ChargeLimit.FreeHessian.leading",
    "ChargeLimit.FreeHessian.branch_expansion",
    "ChargeLimit.FreeHessian.gauge_cubic",
    "ChargeLimit.FreeHessian.varying",
    "ChargeLimit.LocalHaar.cosines",
    "ChargeLimit.FreeHessian.activity",
    "ChargeLimit.Saddle.Model",
    "ChargeLimit.Saddle.models",
    "ChargeLimit.Saddle.Fits",
    "ChargeLimit.Saddle.Doubling",
    "ChargeLimit.Saddle.total",
    "ChargeLimit.Saddle.centerMass",
    "ChargeLimit.Saddle.expense",
    "ChargeLimit.Saddle.damping",
    "ChargeLimit.Saddle.tail",
    "ChargeLimit.Saddle.comparison",
    "ChargeLimit.Saddle.reference",
    "ChargeLimit.Saddle.residual",
    "ChargeLimit.Saddle.deviation",
    "ChargeLimit.Saddle.signedDeviation",
    "ChargeLimit.Saddle.width",
    "ChargeLimit.Saddle.errorScale",
    "ChargeLimit.Saddle.estimate",
    "ChargeLimit.Saddle.quantitative",
    "ChargeLimit.Saddle.Converges",
    "ChargeLimit.Saddle.limits",
    "ChargeLimit.Saddle.growing",
    "ChargeLimit.Saddle.joint",
    "ChargeLimit.Propagator.label",
    "ChargeLimit.Propagator.frequency",
    "ChargeLimit.Propagator.eigen",
    "ChargeLimit.Propagator.moment",
    "ChargeLimit.Propagator.flat",
    "ChargeLimit.Propagator.green",
    "ChargeLimit.Propagator.fourier",
    "ChargeLimit.Schatten.hs",
    "ChargeLimit.Schatten.load",
    "ChargeLimit.Schatten.line",
    "ChargeLimit.Propagator.Clean",
    "ChargeLimit.Propagator.Free",
    "ChargeLimit.Propagator.colorLoad",
    "ChargeLimit.Relative.Bound",
    "ChargeLimit.Relative.Cost",
    "ChargeLimit.Relative.core",
    "ChargeLimit.Relative.dirac",
    "ChargeLimit.Relative.ratio",
    "ChargeLimit.Relative.width",
    "ChargeLimit.ComplexLink.color",
    "ChargeLimit.ComplexLink.ray",
    "ChargeLimit.ComplexLink.Patch",
    "ChargeLimit.ComplexLink.place",
    "ChargeLimit.ComplexLink.forward",
    "ChargeLimit.ComplexLink.backward",
    "ChargeLimit.ComplexLink.length",
    "ChargeLimit.ComplexLink.wilson",
    "ChargeLimit.ComplexLink.Domain",
    "ChargeLimit.ComplexLink.family",
    "ChargeLimit.DiskJet.Region",
    "ChargeLimit.DiskJet.step",
    "ChargeLimit.DiskJet.logarithm",
    "ChargeLimit.DiskJet.coefficient",
    "ChargeLimit.DiskJet.Second",
    "ChargeLimit.Massless.value",
    "ChargeLimit.Massless.increment",
    "ChargeLimit.Massless.Chart",
    "ChargeLimit.Saddle.Both",
    "ChargeLimit.Saddle.fermion",
    "ChargeLimit.Laplace.Probe.extent",
    "ChargeLimit.Laplace.Probe.Curves",
    "ChargeLimit.Laplace.Probe.Constants.tame",
    "ChargeLimit.Laplace.Probe.uniform",
    "ChargeLimit.Laplace.Probe.coefficient",
    "ChargeLimit.Saddle.Matching.balance",
    "ChargeLimit.Saddle.Matching.wilsonAt",
    "ChargeLimit.Saddle.Matching.signedAt",
    "ChargeLimit.Saddle.Matching.quantitative",
    "ChargeLimit.Saddle.Matching.shrinking",
    "ChargeLimit.Saddle.Matching.joint",
    "ChargeLimit.Saddle.Matching.coefficients",
    "ChargeLimit.Saddle.Matching.both",
    "ChargeLimit.Screening.screening_eq",
    "ChargeLimit.Screening.wilson_limit",
    "ChargeLimit.Screening.discrete",
    "ChargeLimit.Annulus.logarithm",
    "ChargeLimit.Annulus.angular",
    "ChargeLimit.Infrared.term_bound",
    "ChargeLimit.Infrared.logarithm",
    "ChargeLimit.Infrared.conventional",
    "ChargeLimit.Infrared.fourfold",
    "ChargeLimit.Infrared.limit",
    "ChargeLimit.HardStep.measured",
    "ChargeLimit.HardStep.identity",
    "ChargeLimit.HardStep.limit",
    "ChargeLimit.HardStep.measured_limit",
    "ChargeLimit.LocalResponse.identity",
    "ChargeLimit.LocalResponse.exponential",
    "ChargeLimit.LocalResponse.weighted",
    "ChargeLimit.GaugeWave.area",
    "ChargeLimit.GaugeWave.wilson",
    "ChargeLimit.HardStep.signed_log",
    "ChargeLimit.HardStep.signed_limit",
    "ChargeLimit.HardStep.quantitative",
    "ChargeLimit.HardStep.estimates",
    "ChargeLimit.HardStep.joint",
    "ChargeLimit.HardStep.coefficient_limit",
    "ChargeLimit.AxialSchur.multiplier",
    "ChargeLimit.AxialSchur.optimum",
    "ChargeLimit.AxialSchur.physical",
    "ChargeLimit.AxialSchur.logarithm",
    "ChargeLimit.AxialSchur.joint",
    "ChargeLimit.AxialSchur.coefficient_limit",
    "ChargeLimit.Brascamp.Grid.Rates.bochner",
    "ChargeLimit.Brascamp.Grid.Rates.covariance",
    "ChargeLimit.Brascamp.Mesh.Jet.riemann",
    "ChargeLimit.Brascamp.Mesh.bend_to",
    "ChargeLimit.Brascamp.Mesh.Strong.lower",
    "ChargeLimit.Brascamp.Mesh.Lower.covariance_bound",
    "ChargeLimit.Brascamp.Mesh.Lower.product",
    "ChargeLimit.Brascamp.Mesh.Lower.poincare",
    "ChargeLimit.Brascamp.Mesh.hess_tilt",
    "ChargeLimit.Brascamp.Mesh.tilted_variance",
    "ChargeLimit.Brascamp.Mesh.Lower.laplace",
    "ChargeLimit.Brascamp.Mesh.Lower.square",
    "ChargeLimit.Brascamp.Mesh.Lower.tail",
    "ChargeLimit.Brascamp.Mesh.Lower.excursion",
    "ChargeLimit.BoxLaw.weighted_gap",
    "ChargeLimit.BoxLaw.energy_second",
    "ChargeLimit.BoxLaw.lower",
    "ChargeLimit.BoxLaw.centered",
    "ChargeLimit.BoxLaw.Region.mixed",
    "ChargeLimit.BoxLaw.Region.square",
    "ChargeLimit.BoxLaw.Region.excursion",
    "ChargeLimit.BoxLaw.Region.tail",
    "ChargeLimit.BoxLaw.Region.face",
    "ChargeLimit.BoxLaw.Region.change",
    "ChargeLimit.BoxLaw.rate_exists",
    "ChargeLimit.BoxLaw.Rate.slow",
    "ChargeLimit.BoxLaw.Rate.damp",
    "ChargeLimit.BoxLaw.Region.stiff_bound",
    "ChargeLimit.BoxLaw.optimal",
    "ChargeLimit.BoxLaw.Region.score_covariance",
    "ChargeLimit.BoxLaw.Valid.smooth",
    "ChargeLimit.BoxLaw.Valid.second",
    "ChargeLimit.BoxLaw.Region.identity",
    "ChargeLimit.BoxLaw.exponential",
    "ChargeLimit.BoxLaw.summable_rows",
    "ChargeLimit.BoxLaw.Profile",
    "ChargeLimit.BoxLaw.SmallLoops.links",
    "ChargeLimit.BoxLaw.volume_pack",
    "ChargeLimit.BoxLaw.Fit.integrate",
    "ChargeLimit.BoxLaw.Fit.coefficient",
    "ChargeLimit.BoxLaw.Fit.uniform",
    "ChargeLimit.BoxLaw.actual",
    "ChargeLimit.BoxLaw.Fit.frechet",
    "ChargeLimit.BoxLaw.setup",
    "ChargeLimit.BoxLaw.Setup.diagonal",
    "ChargeLimit.BoxLaw.Tiles.weights",
    "ChargeLimit.BoxLaw.Region.mass_error",
    "ChargeLimit.BoxLaw.Setup.comparison",
    "ChargeLimit.BoxLaw.entry",
    "ChargeLimit.BoxLaw.Setup.entry_bound",
    "ChargeLimit.BoxLaw.Setup.entries",
    "ChargeLimit.BoxLaw.Setup.rows",
    "ChargeLimit.BoxLaw.Setup.variation",
    "ChargeLimit.BoxLaw.Setup.gradients",
    "ChargeLimit.BoxLaw.Setup.area",
    "ChargeLimit.BoxLaw.Setup.measured",
    "ChargeLimit.BoxLaw.Setup.readings",
    "ChargeLimit.BoxLaw.logarithm",
    "ChargeLimit.BoxLaw.Readings.joint",
    "ChargeLimit.BoxLaw.Readings.at_log",
    "ChargeLimit.BoxLaw.Region.half",
    "ChargeLimit.BoxLaw.Region.radial",
    "ChargeLimit.BoxLaw.Controlled.poincare",
    "ChargeLimit.BoxLaw.Controlled.twice",
    "ChargeLimit.BoxLaw.Controlled.moment",
    "ChargeLimit.BoxLaw.Controlled.cover_bound",
    "ChargeLimit.BoxLaw.fourth_cover",
    "ChargeLimit.BoxLaw.fourth_moment",
    "ChargeLimit.BoxLaw.excess_bound",
    "ChargeLimit.BoxLaw.haar_bound",
    "ChargeLimit.BoxLaw.phase_bound",
    "ChargeLimit.BoxLaw.phase_zero",
    "ChargeLimit.BoxLaw.phase_physical",
    "ChargeLimit.BoxLaw.centeredScore_eq",
    "ChargeLimit.BoxLaw.Region.partial_centered",
    "ChargeLimit.BoxLaw.Region.column",
    "ChargeLimit.BoxLaw.scores",
    "ChargeLimit.BoxLaw.Scores.exponential",
    "ChargeLimit.BoxLaw.Scores.uniform",
    "ChargeLimit.BoxLaw.fourth_symmetric",
    "ChargeLimit.BoxLaw.Profile.four",
    "ChargeLimit.BoxLaw.PhaseBound.jet",
    "ChargeLimit.BoxLaw.PhaseBound.layer_second",
    "ChargeLimit.BoxLaw.PhaseBound.layer_fourth",
    "ChargeLimit.BoxLaw.PhaseBound.taylor",
    "ChargeLimit.BoxLaw.Scores.curvature",
    "ChargeLimit.BoxLaw.Scores.taylor",
    "ChargeLimit.BoxLaw.log_quadratic",
    "ChargeLimit.BoxLaw.Scores.expansion",
    "ChargeLimit.BoxLaw.Setup.expansion",
    "ChargeLimit.BoxLaw.polarized_probe",
    "ChargeLimit.BoxLaw.cubic_section",
    "ChargeLimit.BoxLaw.quartic_section",
    "ChargeLimit.BoxLaw.Expansion.compare",
    "ChargeLimit.BoxLaw.minimum_quartic",
    "ChargeLimit.BoxLaw.Setup.along",
    "ChargeLimit.BoxLaw.Setup.normalized_ball",
    "ChargeLimit.BoxLaw.Setup.rate_control",
    "ChargeLimit.BoxLaw.Setup.slope",
    "ChargeLimit.BoxLaw.Setup.increments",
    "ChargeLimit.BoxLaw.Setup.finite_readings",
    "ChargeLimit.BoxLaw.finite_logarithm",
    "ChargeLimit.BoxLaw.amplitude_bounded",
    "ChargeLimit.BoxLaw.FiniteReadings.joint",
    "ChargeLimit.BoxLaw.classical_pair",
    "ChargeLimit.BoxLaw.Channel.formula",
    "ChargeLimit.BoxLaw.Setup.direct",
    "ChargeLimit.BoxLaw.direct_logarithm",
    "ChargeLimit.BoxLaw.DirectWindow.physical",
    "ChargeLimit.BoxLaw.DirectWindow.error",
    "ChargeLimit.BoxLaw.DirectWindow.tracking",
    "ChargeLimit.BoxLaw.DirectWindow.joint",
    "ChargeLimit.BoxLaw.DirectWindow.at_log",
    "ChargeLimit.BoxLaw.DirectWindow.density_limit",
    "ChargeLimit.BoxLaw.Channel.continuous",
    "ChargeLimit.BoxLaw.AffineBound.spec",
    "ChargeLimit.BoxLaw.AffineBound.strict",
    "ChargeLimit.BoxLaw.fixed_multiplier",
    "ChargeLimit.BoxLaw.Setup.calibration",
    "ChargeLimit.BoxLaw.calibration",
    "ChargeLimit.BoxLaw.Calibration.exact_fit",
    "ChargeLimit.BoxLaw.Calibration.inverse_limit",
    "ChargeLimit.BoxLaw.Calibration.fit_limit",
    "ChargeLimit.BoxLaw.Calibration.shift",
    "ChargeLimit.BoxLaw.Calibration.fit_error",
    "ChargeLimit.VectorLoop.diff_eq",
    "ChargeLimit.VectorLoop.bare_eq",
    "ChargeLimit.VectorLoop.ghost_rules",
    "ChargeLimit.VectorLoop.completed_flat",
    "ChargeLimit.VectorLoop.free_inverses",
    "ChargeLimit.VectorLoop.good_vector",
    "ChargeLimit.VectorLoop.works_completion",
    "ChargeLimit.VectorLoop.torus_real",
    "ChargeLimit.VectorLoop.color_dual",
    "ChargeLimit.VectorLoop.acted_right",
    "ChargeLimit.VectorLoop.exponential_hessian",
    "ChargeLimit.VectorLoop.transported_trace",
    "ChargeLimit.VectorLoop.wilson_identity",
    "ChargeLimit.VectorLoop.wilson_entries",
    "ChargeLimit.VectorLoop.gradient_entries",
    "ChargeLimit.VectorLoop.vector_rules",
    "ChargeLimit.VectorLoop.works_vector",
    "ChargeLimit.VectorLoop.scalar_hop",
    "ChargeLimit.VectorLoop.vector_hop",
    "ChargeLimit.VectorLoop.vector_both",
    "ChargeLimit.VectorLoop.ghost_both",
    "ChargeLimit.VectorLoop.vector_transverse",
    "ChargeLimit.VectorLoop.plane_square",
    "ChargeLimit.VectorLoop.total_limit",
    "ChargeLimit.VectorLoop.model_smooth",
    "ChargeLimit.VectorLoop.coefficient_s",
    "ChargeLimit.VectorLoop.coefficient_limit",
    "ChargeLimit.VectorLoop.angular",
    "ChargeLimit.VectorLoop.chart_safe",
    "ChargeLimit.VectorLoop.Change.gradient",
    "ChargeLimit.VectorLoop.Change.wilson",
    "ChargeLimit.VectorLoop.Change.reg",
    "ChargeLimit.VectorLoop.Change.free",
    "ChargeLimit.VectorLoop.Change.vector_law",
    "ChargeLimit.VectorLoop.Change.total_eq",
    "ChargeLimit.VectorLoop.Change.coefficient",
    "ChargeLimit.VectorLoop.raw_entry",
    "ChargeLimit.VectorLoop.mass_even",
    "ChargeLimit.VectorLoop.estimates",
    "ChargeLimit.VectorLoop.raw_eq",
    "ChargeLimit.VectorLoop.hard_integral",
    "ChargeLimit.VectorLoop.soft_integral",
    "ChargeLimit.VectorLoop.band_integral",
    "ChargeLimit.VectorLoop.assemble",
    "ChargeLimit.VectorLoop.expansion",
    "ChargeLimit.VectorLoop.subtracted_limit",
    "ChargeLimit.VectorLoop.fixed_ratio",
    "ChargeLimit.FiniteScreen.lattice_eq",
    "ChargeLimit.FiniteScreen.summable_bound",
    "ChargeLimit.FiniteScreen.radial_bound",
    "ChargeLimit.FiniteScreen.fixed_discrete",
    "ChargeLimit.FiniteScreen.low_eq",
    "ChargeLimit.FiniteScreen.low_convergence",
    "ChargeLimit.FiniteScreen.soft_int",
    "ChargeLimit.FiniteScreen.cube_ae",
    "ChargeLimit.FiniteScreen.high_limit",
    "ChargeLimit.FiniteScreen.boundPart_int",
    "ChargeLimit.FiniteScreen.reassemble",
    "ChargeLimit.FiniteScreen.vacuum_limit",
    "ChargeLimit.FiniteScreen.cost_limit",
    "ChargeLimit.FiniteScreen.log_vanish",
    "ChargeLimit.FiniteScreen.constant",
    "ChargeLimit.FiniteScreen.partner",
    "ChargeLimit.FiniteScreen.partner_step",
    "ChargeLimit.FiniteScreen.combined",
    "ChargeLimit.FiniteScreen.ap_step",
    "ChargeLimit.FiniteScreen.step",
    "ChargeLimit.FiniteScreen.amplitude",
    "ChargeLimit.FiniteScreen.tiny_loss",
    "ChargeLimit.FiniteScreen.exact_cost",
    "ChargeLimit.FiniteScreen.difference",
    "ChargeLimit.FiniteScreen.readout",
    "ChargeLimit.FiniteScreen.translation",
    "ChargeLimit.FiniteScreen.density_gap",
    "ChargeLimit.FiniteScreen.translation_step",
    "ChargeLimit.FiniteScreen.joint",
    "ChargeLimit.FiniteScreen.prediction",
    "ChargeLimit.VectorLoop.FiniteDet.normalized",
    "ChargeLimit.VectorLoop.FiniteDet.jacobi",
    "ChargeLimit.VectorLoop.FiniteDet.loop",
    "ChargeLimit.VectorLoop.FiniteDet.routed",
    "ChargeLimit.VectorLoop.FiniteDet.wrap",
    "ChargeLimit.VectorLoop.FiniteDet.propagators",
    "ChargeLimit.VectorLoop.FiniteDet.weight",
    "ChargeLimit.VectorLoop.FiniteDet.finite",
    "ChargeLimit.VectorLoop.FiniteDet.trace_eq",
    "ChargeLimit.VectorLoop.FiniteDet.nonlinear",
    "ChargeLimit.VectorLoop.FiniteDet.Data2.inverse",
    "ChargeLimit.VectorLoop.FiniteDet.project",
    "ChargeLimit.VectorLoop.FiniteDet.Sampled.realize",
    "ChargeLimit.VectorLoop.FiniteDet.gradient_dual",
    "ChargeLimit.VectorLoop.FiniteDet.Realizes.inv",
    "ChargeLimit.VectorLoop.FiniteDet.replacement",
    "ChargeLimit.VectorLoop.FiniteDet.ghost_op",
    "ChargeLimit.VectorLoop.FiniteDet.completion_op",
    "ChargeLimit.VectorLoop.FiniteDet.faces_ok",
    "ChargeLimit.VectorLoop.FiniteDet.ghost_ok",
    "ChargeLimit.VectorLoop.FiniteDet.vector_ok",
    "ChargeLimit.VectorLoop.FiniteDet.full_loop",
    "ChargeLimit.VectorLoop.FiniteDet.same",
    "ChargeLimit.VectorLoop.FiniteDet.nonzero",
    "ChargeLimit.VectorLoop.FiniteDet.regular",
    "ChargeLimit.VectorLoop.MeshLimit.control",
    "ChargeLimit.VectorLoop.MeshLimit.Control.taylor",
    "ChargeLimit.VectorLoop.MeshLimit.origin",
    "ChargeLimit.VectorLoop.MeshLimit.pointwise",
    "ChargeLimit.VectorLoop.MeshLimit.far",
    "ChargeLimit.VectorLoop.MeshLimit.remainder_int",
    "ChargeLimit.VectorLoop.MeshLimit.low_converges",
    "ChargeLimit.VectorLoop.MeshLimit.excess_limit",
    "ChargeLimit.VectorLoop.MeshLimit.discrepancy",
    "ChargeLimit.VectorLoop.MeshLimit.reading_eq",
    "ChargeLimit.VectorLoop.MeshLimit.comparison",
    "ChargeLimit.VectorLoop.MeshLimit.asymptotic",
    "ChargeLimit.VectorLoop.MeshLimit.gauge_eq",
    "ChargeLimit.VectorLoop.MeshLimit.gauge_limit",
    "ChargeLimit.VectorLoop.MeshLimit.schur_limit",
    "ChargeLimit.VectorLoop.MeshLimit.coupled_limit",
    "ChargeLimit.VectorLoop.MeshLimit.measured_limit",
    "ChargeLimit.VectorLoop.MeshLimit.unit_scale",
    "ChargeLimit.VectorLoop.MeshLimit.gauge_step",
    "ChargeLimit.VectorLoop.MeshLimit.coupled_step",
    "ChargeLimit.VectorLoop.MeshLimit.measured_step",
    "ChargeLimit.VectorLoop.RealWave.polarize",
    "ChargeLimit.VectorLoop.RealWave.backward_s",
    "ChargeLimit.VectorLoop.RealWave.wilson_s",
    "ChargeLimit.VectorLoop.RealWave.smooth",
    "ChargeLimit.VectorLoop.RealWave.real_plane",
    "ChargeLimit.VectorLoop.RealWave.signal_at",
    "ChargeLimit.VectorLoop.RealWave.link_eq",
    "ChargeLimit.VectorLoop.RealWave.first",
    "ChargeLimit.VectorLoop.RealWave.invariant",
    "ChargeLimit.VectorLoop.RealWave.corners_eq",
    "ChargeLimit.VectorLoop.RealWave.forward_eq",
    "ChargeLimit.VectorLoop.RealWave.backward_eq",
    "ChargeLimit.VectorLoop.RealWave.wilson_eq",
    "ChargeLimit.VectorLoop.RealWave.energy_eq",
    "ChargeLimit.VectorLoop.RealWave.pair_eq",
    "ChargeLimit.VectorLoop.RealWave.regular",
    "ChargeLimit.VectorLoop.RealWave.twice_energy",
    "ChargeLimit.VectorLoop.RealWave.mixed_neg",
    "ChargeLimit.VectorLoop.RealWave.response_eq",
    "ChargeLimit.VectorLoop.RealWave.joint_eq",
    "ChargeLimit.VectorLoop.RealWave.joint_limit",
    "ChargeLimit.VectorLoop.Holonomy.phase_shift",
    "ChargeLimit.VectorLoop.Holonomy.wilson_shift",
    "ChargeLimit.VectorLoop.Holonomy.gradient_diag",
    "ChargeLimit.VectorLoop.Holonomy.wilson_diag",
    "ChargeLimit.VectorLoop.Holonomy.ghost_diag",
    "ChargeLimit.VectorLoop.Holonomy.vector_diag",
    "ChargeLimit.VectorLoop.Holonomy.energy_sum",
    "ChargeLimit.VectorLoop.Holonomy.lattice_period",
    "ChargeLimit.VectorLoop.Holonomy.vanishes",
    "ChargeLimit.VectorLoop.Holonomy.profile_scale",
    "ChargeLimit.VectorLoop.Holonomy.bound",
    "ChargeLimit.VectorLoop.Holonomy.stencil_bound",
    "ChargeLimit.VectorLoop.Holonomy.subtracted",
    "ChargeLimit.VectorLoop.Holonomy.tail",
    "ChargeLimit.VectorLoop.Holonomy.absolute",
    "ChargeLimit.VectorLoop.Holonomy.constant_limit",
    "ChargeLimit.VectorLoop.Holonomy.finite_limit",
    "ChargeLimit.VectorLoop.Holonomy.gauge_limit",
    "ChargeLimit.VectorLoop.Holonomy.combined_limit",
    "ChargeLimit.VectorLoop.Holonomy.measured_limit",
    "ChargeLimit.VectorLoop.Holonomy.unit_mass",
    "ChargeLimit.VectorLoop.Holonomy.gauge_step",
    "ChargeLimit.VectorLoop.Holonomy.combined_step",
    "ChargeLimit.VectorLoop.Holonomy.measured_step",
    "ChargeLimit.VectorLoop.FlatGauge.step",
    "ChargeLimit.VectorLoop.FlatGauge.longitudinal",
    "ChargeLimit.VectorLoop.FlatGauge.Pure.prefix",
    "ChargeLimit.VectorLoop.FlatGauge.action",
    "ChargeLimit.VectorLoop.FlatGauge.unit",
    "ChargeLimit.VectorLoop.FlatGauge.test_edge",
    "ChargeLimit.VectorLoop.FlatGauge.Pure.R_eq",
    "ChargeLimit.VectorLoop.FlatGauge.Pure.W_eq",
    "ChargeLimit.VectorLoop.FlatGauge.Same.inv",
    "ChargeLimit.VectorLoop.FlatGauge.Pure.gradient",
    "ChargeLimit.VectorLoop.FlatGauge.Pure.wilson",
    "ChargeLimit.VectorLoop.FlatGauge.Pure.ghost",
    "ChargeLimit.VectorLoop.FlatGauge.Pure.vector",
    "ChargeLimit.VectorLoop.FlatGauge.Pure.det",
    "ChargeLimit.VectorLoop.FlatGauge.Pure.nonzero",
    "ChargeLimit.VectorLoop.FlatGauge.ward",
    "ChargeLimit.VectorLoop.FlatGauge.cancel",
    "ChargeLimit.VectorLoop.FlatGauge.longitudinal_loop",
    "ChargeLimit.VectorLoop.FlatGauge.combined_zero",
    "ChargeLimit.VectorLoop.Secant.W_flip",
    "ChargeLimit.VectorLoop.Secant.even",
    "ChargeLimit.VectorLoop.Secant.stationary",
    "ChargeLimit.VectorLoop.Secant.logarithm",
    "ChargeLimit.VectorLoop.Secant.variation",
    "ChargeLimit.VectorLoop.Secant.gauge_fixed",
    "ChargeLimit.VectorLoop.Secant.joint_fixed",
    "ChargeLimit.VectorLoop.Secant.near_all",
    "ChargeLimit.VectorLoop.Secant.width",
    "ChargeLimit.VectorLoop.Secant.Window.eventual",
    "ChargeLimit.VectorLoop.Secant.Window.gauge_limit",
    "ChargeLimit.VectorLoop.Secant.Window.joint_limit",
    "ChargeLimit.VectorLoop.Secant.Window.step",
    "ChargeLimit.VectorLoop.Secant.experiment",
    "ChargeLimit.VectorLoop.WindowBound.zero_free",
    "ChargeLimit.VectorLoop.WindowBound.Probe.linear_bound",
    "ChargeLimit.VectorLoop.WindowBound.taylor",
    "ChargeLimit.VectorLoop.WindowBound.wilson_cost",
    "ChargeLimit.VectorLoop.WindowBound.joint_remainder",
    "ChargeLimit.VectorLoop.WindowBound.polynomial",
    "ChargeLimit.VectorLoop.WindowBound.simultaneous",
    "ChargeLimit.VectorLoop.WindowBound.step",
    "ChargeLimit.VectorLoop.WindowBound.explicit",
    "ChargeLimit.Bulk.nodes",
    "ChargeLimit.Bulk.analytic",
    "ChargeLimit.Bulk.massless",
    "ChargeLimit.Bulk.local_average",
    "ChargeLimit.Bulk.fiber_bound",
    "ChargeLimit.Bulk.cube_bound",
    "ChargeLimit.Bulk.tree_law",
    "ChargeLimit.Bulk.square_law",
    "ChargeLimit.Bulk.lower",
    "ChargeLimit.Bulk.upper",
    "ChargeLimit.Bulk.pressure",
    "ChargeLimit.Bulk.two_sided",
    "ChargeLimit.Bulk.moment",
    "ChargeLimit.Bulk.tail",
    "ChargeLimit.Bulk.vacuum_tail",
    "ChargeLimit.Bulk.energy",
    "ChargeLimit.Bulk.words",
    "ChargeLimit.Bulk.joint",
    "ChargeLimit.Bulk.strong",
    "ChargeLimit.Bulk.denominator",
    "ChargeLimit.Bulk.equivalence",
    "ChargeLimit.Bulk.normalizers",
    "ChargeLimit.Bulk.recover",
    "ChargeLimit.Bulk.localize",
    "ChargeLimit.Bulk.RestrictedConstruction",
    "ChargeLimit.Bulk.cold_limit",
    "ChargeLimit.Bulk.small_support",
    "ChargeLimit.Bulk.standard_limit",
    "ChargeLimit.Bulk.pressures",
    "ChargeLimit.Plaquettes.density",
    "ChargeLimit.Plaquettes.upper",
    "ChargeLimit.Plaquettes.integral_mixed",
    "ChargeLimit.Plaquettes.entropy",
    "ChargeLimit.Plaquettes.resolution",
    "ChargeLimit.Plaquettes.anti",
    "ChargeLimit.Plaquettes.lower",
    "ChargeLimit.Plaquettes.all_upper",
    "ChargeLimit.Plaquettes.fluctuations",
    "ChargeLimit.Plaquettes.collapse",
    "ChargeLimit.Plaquettes.variational",
    "ChargeLimit.Plaquettes.measured_sandwich",
    "ChargeLimit.Plaquettes.Thermal.contact",
    "ChargeLimit.Plaquettes.Thermal.signed",
    "ChargeLimit.Plaquettes.Thermal.amplitude",
    "ChargeLimit.Plaquettes.Path.vanish",
    "ChargeLimit.Plaquettes.Path.moderate",
    "ChargeLimit.Plaquettes.admits",
    "ChargeLimit.Plaquettes.Path.subtract",
    "ChargeLimit.Plaquettes.Path.diverge",
    "ChargeLimit.Plaquettes.simultaneous",
    "ChargeLimit.Plaquettes.ordered_zero",
    "ChargeLimit.Plaquettes.supply",
    "ChargeLimit.Plaquettes.physical",
    "ChargeLimit.JointLaw.Aligned.law",
    "ChargeLimit.JointLaw.conditional",
    "ChargeLimit.JointLaw.closest",
    "ChargeLimit.JointLaw.expense",
    "ChargeLimit.JointLaw.prediction",
    "ChargeLimit.JointLaw.coercive",
    "ChargeLimit.JointLaw.quadratic",
    "ChargeLimit.JointLaw.spectral",
    "ChargeLimit.JointLaw.constant",
    "ChargeLimit.JointLaw.Spectral.full",
    "ChargeLimit.JointLaw.Spectral.eigenvalues",
    "ChargeLimit.JointLaw.Spectral.determinant",
    "ChargeLimit.JointLaw.chiral_scale",
    "ChargeLimit.JointLaw.Spectral.chiral_det",
    "ChargeLimit.JointLaw.compact",
    "ChargeLimit.JointLaw.limit_bounds",
    "ChargeLimit.JointLaw.positive",
    "ChargeLimit.JointLaw.nonsingular",
    "ChargeLimit.JointLaw.opposite",
    "ChargeLimit.JointLaw.strong",
    "ChargeLimit.JointLaw.simultaneous",
    "ChargeLimit.JointLaw.physical",
    "ChargeLimit.JointLaw.Budget.chain",
    "ChargeLimit.JointLaw.zero",
    "ChargeLimit.JointLaw.variational",
    "ChargeLimit.FlatGauge.curvature",
    "ChargeLimit.FlatGauge.advance",
    "ChargeLimit.FlatGauge.transverse",
    "ChargeLimit.FlatGauge.axial_cost",
    "ChargeLimit.FlatGauge.partial_control",
    "ChargeLimit.FlatGauge.control",
    "ChargeLimit.FlatCost.Budget.change",
    "ChargeLimit.FlatCost.Cost.mul",
    "ChargeLimit.FlatCost.inverse_root",
    "ChargeLimit.FlatCost.difference",
    "ChargeLimit.FlatCost.physical",
    "ChargeLimit.FlatDet.spectrum",
    "ChargeLimit.FlatDet.displacement",
    "ChargeLimit.FlatDet.lower",
    "ChargeLimit.FlatDet.mass_inverse",
    "ChargeLimit.FlatDet.relative_square",
    "ChargeLimit.FlatDet.vacuum_upper",
    "ChargeLimit.FlatDet.vacuum_lower",
    "ChargeLimit.FlatDet.above",
    "ChargeLimit.FlatDet.below",
    "ChargeLimit.FlatPressure.partition_upper",
    "ChargeLimit.FlatPressure.partition_lower",
    "ChargeLimit.FlatPressure.rate",
    "ChargeLimit.FlatPressure.optimize",
    "ChargeLimit.FlatPressure.comparison",
    "ChargeLimit.FlatPressure.Comparison.bound",
    "ChargeLimit.FlatPressure.one_sided",
    "ChargeLimit.FlatPressure.fixed",
    "ChargeLimit.FlatPressure.moving",
    "ChargeLimit.Brillouin.diagonalize",
    "ChargeLimit.Brillouin.determinant",
    "ChargeLimit.Brillouin.product",
    "ChargeLimit.Brillouin.exact_log",
    "ChargeLimit.Brillouin.smooth",
    "ChargeLimit.Brillouin.lipschitz",
    "ChargeLimit.Brillouin.tile_eq",
    "ChargeLimit.Brillouin.choice",
    "ChargeLimit.Brillouin.sum",
    "ChargeLimit.Brillouin.mode_int",
    "ChargeLimit.Brillouin.expression",
    "ChargeLimit.Brillouin.sample_bound",
    "ChargeLimit.Brillouin.continuity_bound",
    "ChargeLimit.Brillouin.uniform",
    "ChargeLimit.Brillouin.finite_limit",
    "ChargeLimit.Brillouin.gap",
    "ChargeLimit.Brillouin.negative",
    "ChargeLimit.Brillouin.comparison",
    "ChargeLimit.Brillouin.massless",
    "ChargeLimit.Brillouin.continuous",
    "ChargeLimit.Brillouin.moving",
    "ChargeLimit.Brillouin.fixed",
    "ChargeLimit.Brillouin.lower_loss",
    "ChargeLimit.Brillouin.iterated",
    "ChargeLimit.NearRay.kernel",
    "ChargeLimit.NearRay.sharp",
    "ChargeLimit.NearRay.disk",
    "ChargeLimit.NearRay.backward",
    "ChargeLimit.NearRay.across",
    "ChargeLimit.NearRay.extrapolate",
    "ChargeLimit.NearRay.witness",
    "ChargeLimit.NearRay.good",
    "ChargeLimit.NearRay.exact_sq",
    "ChargeLimit.NearRay.transfer",
    "ChargeLimit.NearRay.point",
    "ChargeLimit.NearRay.grid",
    "ChargeLimit.NearRay.jacobian",
    "ChargeLimit.NearRay.volume_price",
    "ChargeLimit.NearRay.Test.integrate",
    "ChargeLimit.NearRay.Test.haar",
    "ChargeLimit.NearRay.log_toll",
    "ChargeLimit.OrbitPatch.gauge_dist",
    "ChargeLimit.OrbitPatch.law_mean",
    "ChargeLimit.OrbitPatch.unit",
    "ChargeLimit.OrbitPatch.change",
    "ChargeLimit.OrbitPatch.orbit",
    "ChargeLimit.OrbitPatch.normalized",
    "ChargeLimit.OrbitPatch.bound",
    "ChargeLimit.OrbitPatch.room",
    "ChargeLimit.OrbitPatch.guard_fixed",
    "ChargeLimit.OrbitPatch.Room.product",
    "ChargeLimit.OrbitPatch.marginal_integral",
    "ChargeLimit.OrbitPatch.Room.marginal",
    "ChargeLimit.OrbitPatch.compact",
    "ChargeLimit.OrbitPatch.retained_le",
    "ChargeLimit.OrbitPatch.source_ge",
    "ChargeLimit.OrbitPatch.window",
    "ChargeLimit.OrbitPatch.shift",
    "ChargeLimit.OrbitPatch.Inputs.test",
    "ChargeLimit.OrbitPatch.comparison",
    "ChargeLimit.OrbitPatch.feasible",
    "ChargeLimit.OrbitPatch.expense_le",
    "ChargeLimit.OrbitPatch.law_exists",
    "ChargeLimit.OrbitPatch.Law.lower",
    "ChargeLimit.OrbitPatch.limit",
)


def require(condition, explanation):
    if not condition:
        raise SystemExit(explanation)


def say(s):
    print(s, flush=True)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def run(args, cwd, env=None, *, capture=True):
    p = subprocess.run(args, cwd=cwd, env=env, text=True,
                       stdout=subprocess.PIPE if capture else None,
                       stderr=subprocess.STDOUT)
    if p.returncode or (p.stdout and "PANIC" in p.stdout):
        if p.stdout:
            say(p.stdout)
        raise SystemExit(f"failed ({p.returncode}): {' '.join(map(str,args))}")
    return p.stdout or ""


def lean_file(module):
    return Path(*module.split(".")).with_suffix(".lean")


def compat(module, data):
    """Port pinned in-repo analysis lemmas to the article's Lean 4.32.

    No edits to the assembled article. Keep these substitutions exact
    and fail on drift. Every resulting file is also hashed in the receipt.
    """
    text = data.decode()

    def replace(old, new, count=1):
        nonlocal text
        require(text.count(old) == count, f"unexpected input for {module}: {old!r}")
        text = text.replace(old, new)

    if module == "Paper.TargetTests":
        # With Lean 4.32, the original simp invocations on sigma entries can
        # log Expr.appArg! / appFn! panics even when Lean exits successfully.
        # Expand exactly the affected proof lines. No change of statement.
        replace("  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [sigma,pauli]",
                """  fin_cases μ
  · ext i j
    fin_cases i <;> fin_cases j <;> first | exact star_zero ℂ | exact star_one ℂ
  · ext i j
    fin_cases i <;> fin_cases j
    · exact star_zero ℂ
    · change star I = -I
      simp
    · change star (-I) = I
      simp
    · exact star_zero ℂ
  · ext i j
    fin_cases i <;> fin_cases j
    · exact star_one ℂ
    · exact star_zero ℂ
    · exact star_zero ℂ
    · change star (-1 : ℂ) = -1
      simp
  · change (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1
    simp""")
        replace("  simp [sigma,pauli,← ofReal_pow] at h",
                """  have d (i : Fin 2) : sigma 3 i i = 1 := Matrix.one_apply_eq i
  simp only [show sigma 0 0 0 = 0 from rfl, show sigma 0 1 1 = 0 from rfl,
    show sigma 1 0 0 = 0 from rfl, show sigma 1 1 1 = 0 from rfl,
    show sigma 2 0 0 = 1 from rfl, show sigma 2 1 1 = -1 from rfl, d] at h
  simp [← ofReal_pow] at h""")
        require(sha(text.encode()) ==
                "6e0a2e1fc245f3fdd74663443ff3a27085e2d45897ebc3ac970c03e835054f62",
                "unexpected adapted TargetTests")
    if module == "D4Bridge.TestSeries":
        replace("import Mathlib.Analysis.Distribution.SchwartzSpace\n",
                "import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv\n")
        replace("Summable.of_norm_bounded _ (h 0 0)", "Summable.of_norm_bounded (h 0 0)")
    if module == "SchwartzKernel.Basic":
        replace("import Mathlib\n", """import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.LocallyConvex.Barrelled
""")
        # The new Mathlib supplies the finite-supremum lemma directly.
        start = text.index("  refine Seminorm.continuous_of_le")
        end = text.index("theorem sup_le_sn", start)
        replace(text[start:end], "  exact Seminorm.continuous_finsetSup fun i _ => "
                "(schwartz_withSeminorms ℂ V ℂ).continuous_seminorm i\n\n")
        replace("compContinuousLinearMapL (𝕜 := ℝ) (G := ℂ)",
                "compContinuousLinearMapL (𝕜 := ℝ) (F := ℂ)")
    if module == "SchwartzKernel.Integral":
        replace("(G a)) one_pos", "(G a)) univ_mem")
        replace("(LinearMap.range J₂)", "(LinearMap.range J₂.toLinearMap)")
    if module == "SchwartzKernel.Wave":
        replace("import SchwartzKernel.Basic\n", """import SchwartzKernel.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Pi
""")
        replace("ContinuousLinearMap.smul_apply", "smul_apply")
        replace("innerSL_apply,", "innerSL_apply_apply,")
    if module in ("SchwartzKernel.Atom", "SchwartzKernel.Amb"):
        replace("field_simp; ring", "field_simp")
    if module == "SchwartzKernel.Amb":
        replace("Real.fourierIntegral_eq'", "SchwartzMap.fourier_coe, Real.fourier_eq'")
    if module in ("SchwartzKernel.Points", "SchwartzKernel.Kernel"):
        replace("integral_fintype_prod_eq_prod (Fin k)",
                "integral_fintype_prod_volume_eq_prod (ι := Fin k)")
    if module == "SchwartzKernel.Points":
        # Lean 4.32 already provides the Borel structure on finite
        # dimensional inner product spaces. A second instance for
        # PiLp also matches the article's Euclidean spacetime itself.
        replace("instance : MeasurableSpace (Pts E k) := borel _\n"
                "instance : BorelSpace (Pts E k) := ⟨rfl⟩\n", "")
        replace("image_eq_zero_of_nmem_tsupport", "image_eq_zero_of_notMem_tsupport", 2)
    if module == "SchwartzKernel.Reproduce":
        replace("theorem norm_atom_le", "omit [FiniteDimensional ℝ V] [MeasurableSpace V] "
                "[BorelSpace V] in\ntheorem norm_atom_le")
        replace("""      congrFun ((cut g y f).continuous.fourier_inversion (cut g y f).integrable
        (SchwartzMap.fourierTransformCLM ℂ (cut g y f)).integrable) x""",
                "      by rw [FourierTransform.fourierInv_fourier_eq]")
        replace("Real.fourierIntegralInv_eq'", "SchwartzMap.fourierInv_coe, Real.fourierInv_eq'")
    if module == "SchwartzKernel.Multi":
        replace("import Mathlib\n", """import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Seminorm
""")
        replace("continuous_finset_prod", "continuous_finsetProd")
        replace(", Fin.insertNth_zero]", "]")
        replace("MultilinearMap.add_apply", "add_apply")
        replace("MultilinearMap.smul_apply", "smul_apply")
    if module == "SchwartzKernel.Kernel":
        replace("SchwartzMap.smul_apply", "smul_apply", 2)
    return text.encode()


def inputs(project):
    pins = json.loads((HERE / "upstream-sha256.json").read_text())
    sources = {}
    for key, digest in pins.items():
        path = project / (key if key in TOOLS else lean_file(key))
        data = path.read_bytes()
        require(sha(data) == digest, f"pinned input changed: {path}")
        if key not in TOOLS:
            sources[key] = compat(key, data) if key == "Paper.TargetTests" else data
    require(len(pins) == 102 and set(TOOLS) <= pins.keys(), "incomplete upstream pins")
    for key, expected in BRIDGE.items():
        data = (INPUT / f"{key}.lean").read_bytes()
        require(blob(data) == expected, f"D4Bridge input changed: {key}")
        sources[f"D4Bridge.{key}"] = compat(f"D4Bridge.{key}", data)
    for key, expected in KERNEL.items():
        data = (KERNEL_INPUT / f"{key}.lean").read_bytes()
        require(blob(data) == expected, f"SchwartzKernel input changed: {key}")
        sources[f"SchwartzKernel.{key}"] = compat(f"SchwartzKernel.{key}", data)
    for key, expected in TRANSLATIONS.items():
        data = (TRANSLATIONS_INPUT / f"{key}.lean").read_bytes()
        require(blob(data) == expected, f"translation input changed: {key}")
        # Only the module names in the header change. All declarations
        # and proofs are checked in their original namespaces.
        first, sep, rest = data.partition(b"\n")
        for dep in TRANSLATIONS:
            if first == f"import {dep}".encode():
                first = f"import FiniteTranslations.{dep}".encode()
                break
        sources[f"FiniteTranslations.{key}"] = first + sep + rest
    for src in sorted((HERE / "ChargeLimit").rglob("*.lean")):
        data = src.read_bytes()
        # Convenience check only. The axiom audit and kernel replay below
        # run on the elaborated declarations, independently of this check.
        clean = re.sub(r"/-.*?-/|--[^\n]*", "", data.decode(), flags=re.S)
        forbidden = re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|"
                              r"run_cmd|elab|macro|extern|partial|opaque)\b|"
                              r"set_option\s+(?:debug\.|pp\.|autoImplicit|warningAsError)", clean)
        require(not forbidden, f"unexpected command in {src}: {forbidden}")
        module = ".".join(src.relative_to(HERE).with_suffix("").parts)
        require(lean_file(module) == src.relative_to(HERE) and module not in sources,
                f"ambiguous module name: {src}")
        sources[module] = data
    return sources


def imports(data):
    # Build order only. Lean independently parses each import header below.
    text = re.sub(r"/-.*?-/", "", data.decode(), flags=re.S)
    return re.findall(r"^[ \t]*(?:(?:public|private|meta) +)*import +([\w.]+)", text, re.M)


def parsed_imports(source, data, project, env, lib, stdlib):
    mathlib = project / ".lake/packages/mathlib/.lake/build/lib/lean"
    expected = {(stdlib / "Init.olean").resolve()}
    for module in imports(data):
        root = mathlib if module.split(".")[0] == "Mathlib" else lib
        expected.add((root / lean_file(module).with_suffix(".olean")).resolve())
    actual = run(["lean", "--deps", source], project, env)
    got = {Path(path).resolve() for path in actual.splitlines() if path}
    require(got == expected, f"Lean import mismatch in {source}: {got ^ expected}")


def order_of(sources):
    built = []
    pending = set()
    math = set()

    def visit(module):
        if module in built:
            return
        require(module not in pending, f"cyclic import: {module}")
        require(module in sources, f"unsealed local import: {module}")
        pending.add(module)
        for m in imports(sources[module]):
            if m == "Mathlib" or m.startswith("Mathlib."):
                math.add(m)
            else:
                visit(m)
        pending.remove(module)
        built.append(module)

    visit(ENTRY)
    require(set(built) == set(sources), f"unreachable modules: {sorted(set(sources)-set(built))}")
    require("Mathlib" in math, "article does not have its original Mathlib imports")
    return built, sorted(math)


def packages(project):
    versions = {}
    for info in json.loads((project / "lake-manifest.json").read_text())["packages"]:
        name = info["name"]
        dep = project / ".lake" / "packages" / name
        expected = info["rev"]
        got = run(["git", "rev-parse", "HEAD"], dep).strip()
        require(expected == got, f"{name} revision {got} != {expected}")
        require(not run(["git", "status", "--porcelain", "-uno"], dep).strip(),
                f"{name} has local changes to tracked files")
        versions[name] = got
    require(versions["mathlib"] == MATHLIB, "mathlib mismatch")
    return versions


# Build an external checker from two pinned Git objects. Neither a working
# tree nor an executable supplied by the caller is used as checker code.
L4L = "779c51fdea49c57c60f8039703605faae126b17f"
BATT = "023ce7d62a0531e22a5331e20b587817a80d49ff"
L4L_HASH = "b2ad25efba486406253281e5b109baf2bd8d81db7fb9b74985973fb84d359050"
BATT_HASH = "8c4176eb7ae3d364502a54123f8712fc0beda39471ff8cb2213c2544d6d7d191"
LAKE_CONFIG = """name = "lean4lean"
[[require]]
name = "batteries"
path = "batteries"
[[lean_lib]]
name = "Lean4Lean"
[[lean_exe]]
name = "chargeReplay"
root = "ReplayBundle"
supportInterpreter = true
"""


def archive(repo, ref, paths, target, expected):
    target.mkdir()
    raw = subprocess.check_output(
        ["git", "--no-replace-objects", "archive", "--format=tar", ref, "--", *paths.split()],
        cwd=repo)
    h = hashlib.sha256()
    with tarfile.open(fileobj=io.BytesIO(raw)) as tar:
        for info in tar:
            if info.isdir():
                continue
            dst = target / info.name
            require(info.isreg() and not Path(info.name).is_absolute()
                    and ".." not in Path(info.name).parts, f"unexpected file {info.name}")
            data = tar.extractfile(info).read()
            h.update(info.name.encode() + b"\0" + hashlib.sha256(data).digest())
            dst.parent.mkdir(exist_ok=True, parents=True)
            with dst.open("xb") as out:
                out.write(data)
    require(h.hexdigest() == expected, f"checker archive mismatch at {ref}")


def build_checker(project, checkout, target, clean):
    say(f"CHECKER building Lean4Lean {L4L}")
    archive(checkout, L4L, "LICENSE Lean4Lean Lean4Lean.lean lean-toolchain", target, L4L_HASH)
    archive(project / ".lake/packages/batteries", BATT,
            "Batteries Batteries.lean LICENSE lakefile.toml lake-manifest.json lean-toolchain",
            target / "batteries", BATT_HASH)
    upstream = (target / "lean-toolchain").read_text().strip()
    require(upstream == "leanprover/lean4:v4.32.2", f"unexpected upstream toolchain {upstream}")
    (target / "lean-toolchain").write_text("leanprover/lean4:v4.32.0\n")
    (target / "lakefile.toml").write_text(LAKE_CONFIG)
    driver = (HERE / "checker/ReplayBundle.lean").read_bytes()
    (target / "ReplayBundle.lean").write_bytes(driver)
    require(LEAN in run(["lean", "--version"], target, clean), "checker toolchain mismatch")
    build = run(["lake", "build", "chargeReplay"], target, clean)
    require("sorryAx" not in build and "declaration uses 'sorry'" not in build,
            "unexpected diagnostic in checker build")
    exe = target / ".lake/build/bin/chargeReplay"
    return exe, {"revision": L4L, "batteries": BATT, "checker_source_sha256": L4L_HASH,
                 "batteries_source_sha256": BATT_HASH, "driver_sha256": sha(driver),
                 "config_sha256": sha(LAKE_CONFIG.encode()), "binary_sha256": sha(exe.read_bytes())}


def bundle(audit, counts):
    """Classify every occurrence, including repeated names in distinct modules."""
    items = {}
    observed = Counter()
    for line in audit.splitlines():
        if not line.startswith("BUNDLE "):
            continue
        fields = line.split(" ", 3)
        require(len(fields) == 4, f"bad audit entry: {line}")
        _, kind, m, n = fields
        require(kind in {"theorem", "item", "skipped"} and n and m in counts
                and (m, n) not in items, f"bad audit entry: {line}")
        require(kind != "skipped" or n.endswith("._unsafe_rec"), f"unexpected helper {n}")
        items[m, n] = kind
        observed[m] += 1
    thms = sum(k == "theorem" for k in items.values())
    summary = [s for s in audit.splitlines() if s.startswith("AUDIT ")]
    require(observed == counts and thms > 0, "declaration inventory mismatch")
    require(summary == [f"AUDIT {len(counts)} modules {len(items)} declarations "
                        f"{thms} theorem declarations"], "audit summary mismatch")
    return items


def digest(items):
    return sha(json.dumps(sorted((m, n, k) for (m, n), k in items.items()),
                          separators=(",", ":")).encode())


def check_replay(text, inventory, counts):
    """Require exact coverage and an unambiguous record of every rename."""
    seen, originals, verified = {}, set(), {}
    copies, pending, helpers = {}, set(), []
    proof_names = set()
    checked, skipped = Counter(), Counter()
    lines = text.splitlines()
    require(bool(lines), "empty second replay")
    for line in lines[:-1]:
        if re.fullmatch(r"ChargeReplay:\S+ .+: lean4lean took \d+", line):
            continue
        fields = line.split(" ", 2)
        require(len(fields) == 3, f"bad second replay line: {line}")
        kind, m, tail = fields
        require(m in counts and m not in verified, f"unexpected module: {line}")
        if kind == "verified":
            nums = tail.split()
            require(len(nums) == 3 and all(x.isdecimal() for x in nums), line)
            added, size, raw = map(int, nums)
            require(0 < added <= size == checked[m] and size + skipped[m] == raw == counts[m],
                    f"checker counts mismatch: {line}")
            verified[m] = added
            continue
        if kind == "copy":
            entry = tail.split()
            require(len(entry) == 4, f"bad copy: {line}")
            n, fresh, local, same = entry
            require(fresh == f"ChargeReplay.{m}.{n}" and fresh not in copies
                    and same in ("true", "false") and local == str(n in proof_names).lower()
                    and inventory.get((m, n)) == "theorem", f"bad name provenance: {line}")
            copies[fresh] = (m, n, local == "true", same == "true")
            pending.add(fresh)
            continue
        n = tail
        if n.startswith("ChargeReplay."):
            require(n in pending and copies[n][0] == m and kind == "theorem",
                    f"bad replayed copy: {line}")
            pending.remove(n)
            n = copies[n][1]
        else:
            require(n not in originals, f"unrenamed duplicate: {line}")
            originals.add(n)
            if kind == "theorem":
                proof_names.add(n)
        require((m, n) not in seen and inventory.get((m, n)) == kind,
                f"unexpected declaration: {line}")
        seen[m, n] = kind
        if kind == "skipped":
            helpers.append([m, n])
            skipped[m] += 1
        else:
            checked[m] += 1
    added = sum(verified.values())
    require(lines[-1] == f"closed {len(counts)} modules {added} declarations",
            "missing or invalid checker summary")
    require(verified.keys() == counts.keys() and not pending and seen == inventory,
            "incomplete second replay")
    return {"modules": len(verified), "additions": added, "items": sum(checked.values()),
            "theorems": sum(k == "theorem" for k in seen.values()),
            "inventory_sha256": digest(seen), "helpers": sorted(helpers),
            "copies": copies, "output_sha256": sha(text.encode())}


def second_check(project, exe, env, inventory, counts):
    # Raise the main-thread stack limit for deep recursive proof traversal.
    # This child runs after the pool has shut down. The parent is unaffected.
    import resource

    def stack():
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        wanted = 128 * 1024**2
        if hard != resource.RLIM_INFINITY:
            wanted = min(wanted, hard)
        if soft != resource.RLIM_INFINITY and soft < wanted:
            resource.setrlimit(resource.RLIMIT_STACK, (wanted, hard))

    say("CHECKER replaying the fresh closure in Lean4Lean")
    p = subprocess.run([exe, "ChargeLimit.Results"], cwd=project,
                       env=dict(env, LEAN_NUM_THREADS="1"), preexec_fn=stack,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if p.returncode or "PANIC" in p.stdout:
        say(p.stdout[-5000:])
        raise SystemExit(f"second checker failed ({p.returncode})")
    report = check_replay(p.stdout, inventory, counts)
    say(f"CHECKER {report['modules']} modules, {report['items']} items, "
        f"{report['theorems']} theorem occurrences, {len(report['helpers'])} partial helpers")
    return report


REPLAY_ROOTS = ("ChargeLimit", "D4Bridge", "SchwartzKernel", "FiniteTranslations", "Paper", "YM")


def replay_groups(order, workers):
    """Partition whole leanchecker prefixes. Never split a module from a submodule."""
    require(workers > 0 and len(order) == len(set(order)), "invalid replay partition")
    families = {}
    for m in order:
        root, _, tail = m.partition(".")
        require(root in REPLAY_ROOTS and tail, f"unexpected module: {m}")
        prefix = root
        if workers > 1 and root == "ChargeLimit":
            prefix += "." + tail.split(".")[0]
        families.setdefault(prefix, []).append(m)
    if workers == 1:
        return [(list(REPLAY_ROOTS), list(order))]
    require(workers <= len(families), "more replay workers than module families")
    groups = [([], []) for _ in range(workers)]
    for name, members in sorted(families.items(), key=lambda p: (-len(p[1]), p[0])):
        targets, expected = min(groups, key=lambda g: len(g[1]))
        targets.append(name)
        expected.extend(members)
    return groups


def run_replay(args, project, env):
    """Leave a live log even during multi-hour kernel checks."""
    lines = []
    with subprocess.Popen(args, cwd=project, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as p:
        for line in p.stdout:
            lines.append(line)
            say(line.rstrip("\n"))
        p.wait()
    text = "".join(lines)
    require(not p.returncode and "PANIC" not in text, f"kernel replay failed ({p.returncode})")
    return text


def replay_names(text, expected):
    names = re.findall(r"^replaying (\S+)$", text, re.M)
    require(sorted(names) == sorted(expected),
            f"kernel replay mismatch, missing {sorted(set(expected) - set(names))}, "
            f"unexpected {sorted(set(names) - set(expected))}, "
            f"duplicates {sorted(n for n, k in Counter(names).items() if k > 1)}")
    return names


def kernel_replay(project, env, lib, order, workers):
    required = {lib / lean_file(m).with_suffix(".olean") for m in order}
    require(set(lib.rglob("*.olean")) == required, "unexpected object directory contents")
    groups = replay_groups(order, workers)

    def replay_one(group):
        targets, expected = group
        text = run_replay(["leanchecker", "-v", *targets], project, env)
        return replay_names(text, expected)

    with ThreadPoolExecutor(max_workers=workers) as pool:
        names = [name for group in pool.map(replay_one, groups) for name in group]
    require(sorted(names) == sorted(order), "incomplete combined kernel replay")
    return len(names)


def check(project, jobs, workers, checker=None, replay_threads=1, replay_workers=1):
    audit_data = (HERE / "Audit.lean").read_bytes()
    sources = inputs(project)
    order, math = order_of(sources)
    version = run(["lean", "--version"], project).strip()
    require(LEAN in version and "version 4.32.0," in version, version)
    say(version)
    stdlib = Path(run(["lean", "--print-libdir"], project).strip())
    say(f"PINS article={ARTICLE} donor={DONOR} mathlib={MATHLIB}")
    clean = dict(os.environ, LEAN_NUM_THREADS=str(jobs))
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_RUN", "LEAN_SYSROOT"):
        clean.pop(key, None)
    say("BUILD mathlib dependencies")
    run(["lake", "build", *(f"+{m}:olean" for m in math)], project, clean, capture=False)
    versions = packages(project)
    search = run(["lake", "env", "printenv", "LEAN_PATH"], project, clean).strip()
    # Prevent a previously compiled module of this project from being used.
    allow = []
    for item in search.split(os.pathsep):
        p = (project / item).resolve()
        if p != (project / ".lake/build/lib/lean").resolve():
            allow.append(str(p))
    result = {"lean": version, "article": ARTICLE, "donor": DONOR, "packages": versions,
              "verify_sha256": sha(Path(__file__).read_bytes()),
              "modules": {}, "audit_sha256": sha(audit_data),
              "pin_file_sha256": sha((HERE / "upstream-sha256.json").read_bytes())}
    with tempfile.TemporaryDirectory(prefix="charge-check-") as scratch:
        tmp = Path(scratch)
        if checker:
            exe, metadata = build_checker(project, checker, tmp / "checker", clean)
        lib = tmp / "lib"
        env = dict(clean, LEAN_PATH=os.pathsep.join([str(lib), *allow]))
        base = ["lean", "--trust=0", "-DautoImplicit=false", f"--root={tmp}"]
        def compile_module(m):
            j = order.index(m) + 1
            data = sources[m]
            source = tmp / lean_file(m)
            olean = (lib / lean_file(m)).with_suffix(".olean")
            source.parent.mkdir(exist_ok=True, parents=True)
            olean.parent.mkdir(exist_ok=True, parents=True)
            source.write_bytes(data)
            parsed_imports(source, data, project, env, lib, stdlib)
            options = ["-DwarningAsError=true"] if m.startswith(("ChargeLimit.", "D4Bridge.", "SchwartzKernel.", "FiniteTranslations.")) else []
            say(f"LEAN {j}/{len(order)} {m} {sha(data)}")
            output = run([*base, *options, "-o", olean, source], project, env)
            if output.strip():
                say(output.strip())
            require("PANIC" not in output and "sorryAx" not in output, f"invalid diagnostics in {m}")
            require(olean.is_file(), f"missing object file: {m}")
            require("declaration uses 'sorry'" not in output, f"placeholder in {m}")
            return sha(data)

        graph = TopologicalSorter({m: [n for n in imports(sources[m]) if n in sources]
                                   for m in order})
        graph.prepare()
        with ThreadPoolExecutor(max_workers=workers) as pool:
            active = {}
            while graph.is_active():
                for m in graph.get_ready():
                    active[pool.submit(compile_module, m)] = m
                done, _ = wait(active, return_when=FIRST_COMPLETED)
                for future in done:
                    m = active.pop(future)
                    result["modules"][m] = future.result()
                    graph.done(m)
        audit = tmp / "Audit.lean"
        audit.write_bytes(audit_data)
        say("AUDIT inspecting imported declarations and the input dependencies")
        output = run([*base, "-DwarningAsError=true", audit], project, env)
        say("\n".join(s for s in output.splitlines() if not s.startswith("BUNDLE ")))
        require(re.findall(r"^TRUST ([0-9]+)$", output, re.M) == ["0"], "unexpected Lean trust level")
        result["trust_level"] = 0
        records = re.findall(r"^MODULE (\S+) (\d+)$", output, re.M)
        counts = {m: int(n) for m, n in records}
        require(len(records) == len(counts), "duplicate module in audit")
        expected = set(order)
        require(set(counts) == expected and min(counts.values()) > 0,
                f"audit module mismatch {sorted(expected ^ set(counts))}")
        result["audit"] = [s for s in output.splitlines() if s.startswith(("AUDIT ", "INPUT "))]
        result["declarations"] = counts
        inventory = bundle(output, counts)
        result["inventory_sha256"] = digest(inventory)
        inputs_seen = re.findall(r"^INPUT (\S+) [1-9]\d* declarations$", output, re.M)
        require(tuple(inputs_seen) == INPUTS, f"audit input mismatch: {inputs_seen}")
        require(len(result["audit"]) == len(INPUTS) + 1, "missing audit output")
        if checker:
            result["lean4lean"] = {**metadata, **second_check(project, exe, env, inventory, counts)}
        result["replay_threads"] = replay_threads
        say("REPLAY rechecking every non-mathlib module against its imports")
        result["replay_workers"] = replay_workers
        result["replayed"] = kernel_replay(project, dict(env, LEAN_NUM_THREADS=str(replay_threads)),
                                            lib, order, replay_workers)
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("project", type=Path, help="project produced by the article's port.py assemble")
    ap.add_argument("--jobs", type=int, default=4, help="Lean thread limit during build")
    ap.add_argument("--workers", type=int, default=1, help="independent Lean processes")
    ap.add_argument("--lean4lean", type=Path, metavar="GIT_DIR",
                    help="also build and run the pinned Lean4Lean checker from this local clone")
    ap.add_argument("--replay-threads", type=int, default=1, help="leanchecker threads")
    ap.add_argument("--replay-workers", type=int, default=1, help="independent leanchecker processes")
    ap.add_argument("--receipt", type=Path, help="write a new JSON receipt after all checks pass")
    args = ap.parse_args()
    require(args.jobs > 0, "jobs must be positive")
    require(args.workers > 0, "workers must be positive")
    require(args.replay_threads > 0, "replay threads must be positive")
    require(args.replay_workers > 0, "replay workers must be positive")
    checker = args.lean4lean.resolve() if args.lean4lean else None
    receipt = check(args.project.resolve(), args.jobs, args.workers, checker, args.replay_threads, args.replay_workers)
    if args.receipt:
        with args.receipt.open("x") as out:
            json.dump(receipt, out, sort_keys=True, indent=2)
            out.write("\n")
    say(f"PASS {receipt['replayed']} modules replayed")


if __name__ == "__main__":
    main()
