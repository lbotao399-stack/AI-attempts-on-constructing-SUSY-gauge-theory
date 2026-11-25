-- SPDX-License-Identifier: Apache-2.0
-- Kernel-replay and duplicate-theorem checks adapted from the October VerifyJoint.lean.
import OctoberObjectEquality
import OctoberProofGraph
import Lean.Replay

namespace OctoberRecovery.KernelReplacement
open Lean Elab Command

private def libraries (m : Name) : Bool :=
  ([`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Qq, `Aesop, `ProofWidgets,
    `ImportGraph, `LeanSearchClient, `Plausible, `Cli] : List Name).any (·.isPrefixOf m)

private def permitted : List Name := [`propext, `Quot.sound, `Classical.choice]

/-- Rebuild the dependency graph after simultaneously replacing the supplied theorem bodies.
The initial kernel environment contains only the toolchain and pinned mathlib package family. -/
def replay (pairs : List (Name × Name)) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let targets := pairs.map Prod.snd
  let localProofs := pairs.map Prod.fst
  if targets.isEmpty || targets.eraseDups != targets || localProofs.eraseDups != localProofs ||
      targets.any localProofs.contains then throwError "Expected distinct original and replacement theorem names"
  let replacements := Std.HashMap.ofList (pairs.map Prod.swap)
  let mut checkedNames : NameSet := {}
  let mut boundary : NameSet := {}
  let mut graph : Std.HashMap Name ConstantInfo := {}
  let mut pending := targets.toArray
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if checkedNames.contains n then continue
    checkedNames := checkedNames.insert n
    let some ci := env.checked.get.find? n | throwError "Missing dependency {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Missing owner of {n}"
    if libraries env.header.modules[idx.toNat]!.module then
      let axioms ← collectAxioms n
      unless axioms.all permitted.contains do throwError "Unexpected axiom at library boundary {n}: {axioms}"
      boundary := boundary.insert n
      continue
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial dependency {n}"
    if ci matches .axiomInfo _ then throwError "Nonlibrary axiom {n}"
    let entry ← match replacements[n]? with
      | none => pure ci
      | some replacement => do
        let .thmInfo ref := ci | throwError "Published target is not a theorem: {n}"
        let some (.thmInfo alt) := env.checked.get.find? replacement | throwError "Missing proof {replacement}"
        unless ref.levelParams.length == alt.levelParams.length do throwError "Universe mismatch at {n}"
        pure (.thmInfo {ref with value := mkConst replacement (ref.levelParams.map Level.param)})
    graph := graph.insert n entry
    pending := pending ++ (ProofGraph.references entry).toArray
  let externalImports := env.header.modules.filterMap fun m =>
    if libraries m.module then some ({module := m.module} : Import) else none
  let base ← liftIO <| importModules externalImports {}
  for m in base.header.modules do
    unless libraries m.module do throwError "Nonlibrary module in initial environment: {m.module}"
  for n in localProofs ++ targets do
    if base.contains n || !graph.contains n then throwError "Invalid proof boundary at {n}"
  for n in boundary do
    let some actual := base.checked.get.find? n | throwError "Missing library dependency {n}"
    let some ambient := env.checked.get.find? n | throwError "Missing ambient dependency {n}"
    unless ObjectComparison.sameConstant ambient actual do
      throwError "Library declaration differs in fresh kernel: {n}"

  let mut librarySeen : NameSet := {}
  let mut libraryPending := boundary.toArray
  while !libraryPending.isEmpty do
    let n := libraryPending.back!
    libraryPending := libraryPending.pop
    if librarySeen.contains n then continue
    librarySeen := librarySeen.insert n
    let some ci := base.checked.get.find? n | throwError "Missing transitive library dependency {n}"
    if ci matches .axiomInfo _ then
      unless permitted.contains n do throwError "Unexpected fresh-library axiom {n}"
    libraryPending := libraryPending ++ (ProofGraph.references ci).toArray
  let mut replayGraph := graph
  let mut aliases := #[]
  for (n, ci) in graph do
    if let some duplicate := base.checked.get.find? n then
      let .thmInfo ref := duplicate | throwError "Non-theorem in initial environment at {n}"
      let .thmInfo added := ci | throwError "Non-theorem collision at {n}"
      unless added.levelParams == ref.levelParams && added.type == ref.type && added.all == ref.all do
        throwError "Duplicate theorem statement differs at {n}"
      let axioms ← withEnv base <| collectAxioms n
      unless axioms.all permitted.contains do throwError "Unexpected axiom in library duplicate {n}"
      let fresh := Name.str n "_octoberReplacementReplay"
      if env.contains fresh || base.contains fresh || replayGraph.contains fresh then
        throwError "Duplicate kernel alias at {fresh}"
      replayGraph := replayGraph.insert fresh (.thmInfo {added with name := fresh, all := [fresh]})
      aliases := aliases.push fresh
  liftIO <| IO.eprintln s!"Replaying {graph.size} declarations with {targets.length} theorem bodies replaced"
  let verified ← liftIO <| base.replay replayGraph
  for n in (localProofs ++ targets).toArray ++ aliases do
    let some (.thmInfo actual) := verified.checked.get.find? n | throwError "Kernel omitted {n}"
    let some (.thmInfo expected) := replayGraph[n]? | throwError "Missing replacement graph entry {n}"
    unless actual.levelParams == expected.levelParams && actual.type == expected.type &&
      actual.value == expected.value do throwError "Kernel proof differs at {n}"
  for (replacement, original) in pairs do
    let some (.thmInfo result) := verified.checked.get.find? original | throwError "Kernel omitted {original}"
    unless result.value == mkConst replacement (result.levelParams.map Level.param) do
      throwError "Original proof body survived at {original}"
  logInfo m!"KERNEL_REPLACEMENTS_PASS declarations={graph.size} external={boundary.size} replaced={targets.length} aliases={aliases.size}"

end OctoberRecovery.KernelReplacement
